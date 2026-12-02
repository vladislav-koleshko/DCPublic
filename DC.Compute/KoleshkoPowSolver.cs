using System.Buffers.Text;
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text;

namespace DC.Compute;

public sealed class KoleshkoPowSolver : IPowSolver
{
    public const int TaskCount = 100;
    public const int MaximumDifficultyBits = 24;
    public const int MaximumWorkers = TaskCount;

    private const int ChunkSize = 65_536;          // Размер диапазона nonce на одну атомарную выдачу
    private const int TelemetryBatchSize = 4_096;  // Интервал сброса счётчиков и проверки отмены

    private static readonly byte[] HeaderPrefix = "BSU-POW-1|"u8.ToArray();

    private sealed class SearchState
    {
        public readonly int[] IsSolved = new int[TaskCount];
        public readonly int[] IsStarted = new int[TaskCount];
        public readonly long[] NextNonce = new long[TaskCount];
        public readonly PowSolution?[] Solutions = new PowSolution?[TaskCount];
        public int NextPrimaryTask;
        public int SolvedCount;
        public long TotalAttempts;
    }

    public async Task<PowResult> SolveAsync(
        string seed,
        int difficultyBits,
        int workerCount,
        IProgress<PowProgress>? progress,
        CancellationToken cancellationToken,
        PowTelemetry? telemetry = null)
    {
        if (seed is null || seed.Length != 6 || seed.Any(character => character is < '0' or > '9'))
            throw new ArgumentException("The seed must contain exactly six decimal digits (0–9).", nameof(seed));
        if (difficultyBits is < 1 or > MaximumDifficultyBits)
            throw new ArgumentOutOfRangeException(nameof(difficultyBits), "Difficulty must be between 1 and 24 bits.");
        if (workerCount is < 1 or > MaximumWorkers)
            throw new ArgumentOutOfRangeException(nameof(workerCount), "Worker count must be between 1 and 100.");

        byte[] seedBytes = Encoding.UTF8.GetBytes(seed);
        int fullZeroBytes = difficultyBits >> 3;
        int remZeroBits = difficultyBits & 7;

        var state = new SearchState();
        var workers = new Task[workerCount];

        var stopwatch = Stopwatch.StartNew();
        telemetry?.Start();

        try
        {
            for (int w = 0; w < workerCount; w++)
            {
                int workerIndex = w;
                workers[w] = Task.Factory.StartNew(
                    () => WorkerLoop(
                        workerIndex,
                        seedBytes,
                        fullZeroBytes,
                        remZeroBits,
                        state,
                        progress,
                        telemetry,
                        cancellationToken),
                    CancellationToken.None,
                    TaskCreationOptions.LongRunning,
                    TaskScheduler.Default);
            }

            await Task.WhenAll(workers).ConfigureAwait(false);
        }
        finally
        {
            stopwatch.Stop();
            telemetry?.Finish();
        }

        var foundSolutions = new List<PowSolution>(Volatile.Read(ref state.SolvedCount));
        for (int i = 0; i < TaskCount; i++)
        {
            if (state.Solutions[i] is { } solution)
            {
                foundSolutions.Add(solution);
            }
        }

        return new PowResult(
            Solutions: foundSolutions,
            Elapsed: stopwatch.Elapsed,
            CompletedChallenges: foundSolutions.Count,
            WorkerCount: workerCount,
            HashAttempts: Volatile.Read(ref state.TotalAttempts));
    }

    private static void WorkerLoop(
        int workerIndex,
        byte[] seedBytes,
        int fullZeroBytes,
        int remZeroBits,
        SearchState state,
        IProgress<PowProgress>? progress,
        PowTelemetry? telemetry,
        CancellationToken cancellationToken)
    {
        // "BSU-POW-1|" (10) + seed (6) + "|" (1) + taskId (2) + "|" (1) + ulong.MaxValue (20) = 40 байт
        Span<byte> inputBuffer = stackalloc byte[48];
        Span<byte> hashBuffer = stackalloc byte[32];

        HeaderPrefix.CopyTo(inputBuffer);
        int offsetAfterHeader = HeaderPrefix.Length;
        seedBytes.CopyTo(inputBuffer[offsetAfterHeader..]);
        int taskIdOffset = offsetAfterHeader + seedBytes.Length;
        inputBuffer[taskIdOffset] = (byte)'|';
        taskIdOffset++;

        int helpCursor = (workerIndex * 13) % TaskCount;

        while (!cancellationToken.IsCancellationRequested && Volatile.Read(ref state.SolvedCount) < TaskCount)
        {
            int taskId = AcquireNextTask(state, ref helpCursor);
            if (taskId < 0)
            {
                break;
            }

            if (!Utf8Formatter.TryFormat(taskId, inputBuffer[taskIdOffset..], out int taskIdLen))
            {
                continue;
            }

            int nonceOffset = taskIdOffset + taskIdLen;
            inputBuffer[nonceOffset] = (byte)'|';
            nonceOffset++;

            int lane = telemetry?.BeginWork(taskId, workerIndex) ?? -1;
            long localAttempts = 0;

            try
            {
                if (Interlocked.CompareExchange(ref state.IsStarted[taskId], 1, 0) == 0)
                {
                    progress?.Report(new PowProgress(
                        taskId,
                        null,
                        Volatile.Read(ref state.SolvedCount),
                        Volatile.Read(ref state.TotalAttempts)));
                }

                while (!cancellationToken.IsCancellationRequested && Volatile.Read(ref state.IsSolved[taskId]) == 0)
                {
                    long rawStart = Interlocked.Add(ref state.NextNonce[taskId], ChunkSize) - ChunkSize;
                    if (rawStart < 0)
                    {
                        break;
                    }

                    ulong nonce = (ulong)rawStart;
                    ulong chunkEnd = nonce + ChunkSize;
                    int batchCounter = 0;

                    for (; nonce < chunkEnd; nonce++)
                    {
                        if (batchCounter == TelemetryBatchSize)
                        {
                            if (cancellationToken.IsCancellationRequested || Volatile.Read(ref state.IsSolved[taskId]) != 0)
                            {
                                break;
                            }

                            Interlocked.Add(ref state.TotalAttempts, localAttempts);
                            telemetry?.AddAttempts(lane, taskId, localAttempts);
                            localAttempts = 0;
                            batchCounter = 0;
                        }

                        if (!Utf8Formatter.TryFormat(nonce, inputBuffer[nonceOffset..], out int nonceLen))
                        {
                            break;
                        }

                        SHA256.HashData(inputBuffer[..(nonceOffset + nonceLen)], hashBuffer);
                        localAttempts++;
                        batchCounter++;

                        if (HasLeadingZeroBits(hashBuffer, fullZeroBytes, remZeroBits))
                        {
                            if (Interlocked.CompareExchange(ref state.IsSolved[taskId], 1, 0) == 0)
                            {
                                var solution = new PowSolution(taskId, nonce);
                                state.Solutions[taskId] = solution;

                                long recordedAttempts = Interlocked.Add(ref state.TotalAttempts, localAttempts);
                                telemetry?.AddAttempts(lane, taskId, localAttempts);
                                localAttempts = 0;

                                int recordedCompleted = Interlocked.Increment(ref state.SolvedCount);
                                telemetry?.Solved(taskId);
                                progress?.Report(new PowProgress(taskId, solution, recordedCompleted, recordedAttempts));
                            }

                            break;
                        }
                    }
                }
            }
            finally
            {
                if (localAttempts > 0)
                {
                    Interlocked.Add(ref state.TotalAttempts, localAttempts);
                    telemetry?.AddAttempts(lane, taskId, localAttempts);
                }

                telemetry?.EndWork(lane);
            }
        }
    }

    private static int AcquireNextTask(SearchState state, ref int helpCursor)
    {
        // Фаза 1: динамическая раздача свободных задач по одной на воркер
        while (true)
        {
            int candidate = Interlocked.Increment(ref state.NextPrimaryTask) - 1;
            if (candidate >= TaskCount)
            {
                break;
            }

            if (Volatile.Read(ref state.IsSolved[candidate]) == 0)
            {
                return candidate;
            }
        }

        // Фаза 2: кооперативный добор оставшихся сложных задач освободившимися потоками
        for (int i = 0; i < TaskCount; i++)
        {
            int idx = (helpCursor + i) % TaskCount;
            if (Volatile.Read(ref state.IsSolved[idx]) == 0)
            {
                helpCursor = (idx + 1) % TaskCount;
                return idx;
            }
        }

        return -1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool HasLeadingZeroBits(ReadOnlySpan<byte> hash, int fullZeroBytes, int remZeroBits)
    {
        for (int i = 0; i < fullZeroBytes; i++)
        {
            if (hash[i] != 0)
            {
                return false;
            }
        }

        return remZeroBits == 0 || (hash[fullZeroBytes] >> (8 - remZeroBits)) == 0;
    }
}