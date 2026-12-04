# Sequencing Restoration Plan: Best of Both, Zero Loss

**Read `SEQUENCING-COMPARISON.md` FIRST.** It explains what's good in the current PR (don't touch), what was removed (must restore), and the hard rules for all code changes. This document assumes you've read it.

**Goal:** Merge the original's full capability set and metal-to-meta performance philosophy with the PR's genuine improvements (bug fixes, hardening, DSL layer, new capabilities). Zero performance regression. Zero capability loss. Architectural coherence throughout.

**Base:** PR #7346 codebase (it has the DSL layer, bug fixes, Phreak lifecycle stubs filled in). Restore into this base.

**How to use this plan:**
- Each phase lists specific changes with file paths, design rationale, and code sketches.
- Follow the phase ordering — later phases depend on earlier ones.
- For each change, the plan explains what the original did, what the PR did, and what the merged design should be. The merged design is often different from both — it takes the best of each and sometimes adds new optimisations.
- Before committing any change, verify it against all 17 review dimensions in the "Review Dimensions" section below.
- If in doubt about whether a change is acceptable, check the "Hard Rules" in `SEQUENCING-COMPARISON.md`. Performance constraints are non-negotiable.

---

## Review Dimensions

Every change — in this plan and in future work on the sequencing engine — is evaluated across these 17 dimensions. They serve as the review checklist for any PR, refactor, or capability addition.

### Performance Dimensions (Metal to Meta)

| # | Dimension | Question to Ask |
|---|-----------|----------------|
| 1 | **Hot-path allocation** | Does this introduce any `new`, lambda, boxing, iterator, or stream on the signal dispatch path? |
| 2 | **Cache locality** | Does this introduce pointer chasing, linked lists, or scattered memory access on a hot path? Are data structures contiguous and prefetcher-friendly? |
| 3 | **JIT compilation** | Does this break monomorphic call sites? Use non-`final` fields where `final` works? Defeat escape analysis? |
| 4 | **Inlining depth** | Does this add method levels that push the hot path past HotSpot's 9-level budget? |
| 5 | **Branch prediction** | Does this put the rare case in the fall-through position? Is the common case an early return? |
| 6 | **Method dispatch** | Does this add virtual dispatch where concrete/static dispatch works? Does it undo unrolled dispatch patterns? |
| 7 | **Data representation** | Does this use object wrappers where primitives work? Collections where arrays work? Modulo where bitmask works? |
| 8 | **GC pressure** | Does this increase young-gen allocation rate during sustained throughput? Does it introduce card-marking overhead? |
| 9 | **Instruction cache** | Does this bloat hot methods with cold code (error handling, diagnostics, rare paths)? Are cold paths factored out? |
| 10 | **Search/index scalability** | Is the cost proportional to matches, not candidates? Does the strategy scale up and down? Is the index maintenance cost zero or near-zero? |

### Design Dimensions (Coherence and Usability)

| # | Dimension | Question to Ask |
|---|-----------|----------------|
| 11 | **Capability completeness** | Is every capability the original supported still achievable? The implementation can — and should — differ when the alternative is cleaner, faster, or simpler. What's non-negotiable is the capability surface, not the code path. |
| 12 | **Capability integration** | Do new and restored features compose without tension? Can loops + timeouts + sub-sequences + counters + reversion + veto all coexist in the same sequence? |
| 13 | **Correctness** | Are bug fixes preserved? Are re-entrancy guards in place? Are bounds checked at construction? Are monotonicity invariants maintained? |
| 14 | **API ergonomics** | Are builders used instead of error-prone multi-arg constructors? Does misconfiguration fail fast with contextual messages? Is the DSL intuitive? |
| 15 | **Execution path structure** | Can someone trace the path from event arrival → constraint → signal → gate → step transition → sequence advancement by reading the code linearly for the common case? Is the hot path visibly separated from cold paths (timers, error handling, diagnostics)? Does delegation clarify the flow or obscure what actually happens? A method chain that bounces through 6 files to do one thing is a design smell regardless of how well-named each method is. |
| 16 | **Readability** | Is naming consistent? Is the state machine lifecycle documented? Are hot/cold field regions visible in the code structure? |
| 17 | **Immutability** | Are runtime structures frozen after build? Do `final` fields enforce it? Is accidental mutation of gate topology, step arrays, or controller state impossible? |

### Decision Principle

**Every change — restoration, improvement, or new addition — must be demonstrably the best design for its context.** "Best" is evaluated across all 17 dimensions, with this hierarchy:

1. **Performance trumps non-performance design choices.** If a cleaner API adds a virtual dispatch to the hot path, the cleaner API loses. If a more readable method structure adds an inlining level that pushes past the JIT budget, the more readable structure loses. Performance is the tiebreaker and the override.

2. **Among performance-equivalent alternatives, prefer the one that scores highest on design dimensions** (execution path clarity, API ergonomics, capability integration, readability).

3. **Neither the original nor the PR is automatically correct.** If the PR found a better way, use it. If the original had a better pattern, restore it. If neither is optimal, design something new. The goal is the best possible design, not loyalty to either codebase.

---

## Terminology

These terms have specific meanings in the sequencing engine. Use them consistently:

| Term | Meaning |
|------|---------|
| **filter** | `DynamicFilter` — the container that holds a constraint and routes matching events to signal adapters |
| **constraint** | `AlphaNodeFieldConstraint` or `BetaConstraint` — the evaluation logic that tests whether an event matches a filter |
| **predicate** (gate) | `LongBiPredicate` — the boolean function on a `LogicGate` that determines if the gate's bitmask satisfies its condition (e.g., `Gates::and`, `Gates::or`) |
| **predicate** (loop) | `Predicate<SequenceMemory>` — the condition that determines whether a `LoopController` should repeat |
| **adapter** | `SignalAdapter` — routes a matched event from a `DynamicFilter` to a `LogicGate` at a specific bit index |
| **processor** | `SignalProcessor` — abstract base for anything that consumes a signal: `LogicGate`, `ConditionalSignalCounter`, `TerminatingSignalProcessor`, `VetoSignalProcessor`, `LogicGateOutputSignalProcessor` |
| **gate** | `LogicGate` — evaluates a bitmask of received signals against a predicate to determine if a step condition is met |
| **circuit** | `LogicCircuit` — a group of `LogicGate`s that form one step's signal processing |
| **step** | One stage in a `Sequence` — has a circuit (or sub-sequence, or action) |
| **sequence** | `Sequence` — an ordered array of steps with a controller managing transitions |
| **controller** | `SequenceController` — owns the lifecycle (start/next/end/restart) of a sequence |
| **register** | A slot in a primitive array (`long[]`, `boolean[]`) used to store per-gate or per-counter state — named by analogy with CPU registers |

---

## Performance Principles

Every change in this plan is evaluated against these non-negotiable constraints:

1. **Zero allocation on the signal hot path.** The path `assertObject → DynamicFilter → SignalAdapter → LogicGate → output → Sequence.next` must create no objects. No lambdas, no boxing, no iterators, no streams, no `new` of any kind.

2. **Minimum virtual dispatch.** The hot path currently has 3 virtual calls (SignalProcessor.consume × 2, LongBiPredicate.test). That's the floor. Restored features must not add more unless unavoidable.

3. **Register-indexed primitives over objects.** State lives in `long[]`, `boolean[]`, `int[]` — never in enum arrays, wrapper objects, or collections of state objects.

4. **Lazy allocation for optional features.** Counter memory, job handles, sub-sequence memory — allocated on first use, not eagerly. Null-check is cheaper than empty-array iteration.

5. **Power-of-2 bitmask arithmetic** everywhere a modulo or index wrap is needed.

6. **No method exists solely to redirect to another method.** If a method's only job is to call another method with the same parameters, inline it.

7. **CPU-friendly patterns.** Unrolled dispatch for small fixed-size targets. Fall-through switches. Branch-prediction-friendly hot paths (common case first, rare case in else/default).

---

## Phase 1: Foundational Performance

These are prerequisites — they fix performance issues in the PR base and restore metal-to-meta patterns before any capability work begins.

### 1.1 Restore unrolled switch in LogicGateOutputSignalProcessor

**Comparison:** Section 3.6 (Performance Regressions, item 1); Section 2.1 (LogicGateOutputSignalProcessor verdict: MIXED)
**Instructions:** P2 (minimum dispatch), P7 (common-case-first), P10 (no linked lists)

**File:** `drools-base/.../signalprocessors/LogicGateOutputSignalProcessor.java`

**What:** Bring back the 1-4 target fall-through switch dispatch with pre-extracted `gate1`/`index1` through `gate4`/`index4` fields. Keep the PR's `clearParentBit()` but extend it for multi-target dispatch (clear all parent gates' bits in the same unrolled pattern).

**Why:** The original pre-extracted fields avoid array indexing. The fall-through switch avoids loop overhead and branch misprediction. For ≤4 targets (the dominant case in composite gate topologies), this is strictly faster than any loop or multi-object dispatch.

**Design:**
```
Constructor: LogicGateOutputSignalProcessor(SignalIndex... signalIndexes)
  - Extract gate1/index1 through gate4/index4 from array
  - Store SignalIndex[] for fallback loop (5+ targets)
  
consume(memory, vr):
  switch (count) {
    case 4: gate4.consume(index4, memory, vr); // fall through
    case 3: gate3.consume(index3, memory, vr);
    case 2: gate2.consume(index2, memory, vr);
    case 1: gate1.consume(index1, memory, vr); break;
    default: for (SignalIndex si : signalIndexes) si.getGate().consume(si.getBitIndex(), memory, vr);
  }

clearParentBit(memory):
  switch (count) {
    case 4: gate4.clearInputBit(index4, memory); // fall through
    case 3: gate3.clearInputBit(index3, memory);
    case 2: gate2.clearInputBit(index2, memory);
    case 1: gate1.clearInputBit(index1, memory); break;
    default: for (SignalIndex si : signalIndexes) si.getGate().clearInputBit(si.getBitIndex(), memory);
  }
```

**Performance gain:** Eliminates virtual dispatch overhead for the common 1-target case (direct field access vs single-element array), and enables multi-parent fan-out without multiple processor objects.

### 1.2 Cache ContextEntry in DynamicFilter for beta constraints

**Comparison:** Section 3.6 (Performance Regressions, item 2); Section 2.4 (DynamicFilter verdict: GENUINE HARDENING)
**Instructions:** P1 (zero allocation), P5 (lazy allocation)

**File:** `drools-base/.../DynamicFilter.java`

**What:** The PR creates `betaConstraint.createContext()` on every `test()` call — object allocation in the hot path. Cache the `ContextEntry` as a field on DynamicFilter, created once when the constraint is set.

**Design:**
```
Field: private ContextEntry betaContextEntry;  // null for alpha-only filters

Constructor/init: if beta constraint → betaContextEntry = betaConstraint.createContext();

test(factHandle, memory, vr):
  betaContextEntry.updateFromTuple(anchorTuple);  // reuse, don't recreate
  return betaConstraint.isAllowedCachedRight(factHandle, betaContextEntry);
```

**Performance gain:** Eliminates one object allocation per beta-constrained signal on the hot path. The `ContextEntry` is mutable evaluation state — it's designed to be reused.

**Additional optimisation:** Cache the alpha/beta distinction as a `final boolean hasDeclarations` field on DynamicFilter, computed once in the constructor from `constraint.getRequiredDeclarations().length > 0`. The current code calls `constraint.getRequiredDeclarations().length` on every `assertObject()` — if `getRequiredDeclarations()` allocates a new array each time, this is an allocation per event. Even if it returns a cached array, it's an unnecessary method call + array length access on the hot path. The cached boolean eliminates both.

### 1.3 Restore NOR and NAND gates

**Comparison:** Section 3.2 (Capabilities Removed, item 7); Section 2.1 (Gates.java)
**Instructions:** P4 (bitmask arithmetic), P13 (capability completeness)

**File:** `drools-base/.../signalprocessors/Gates.java`

**What:** Add back:
```java
public static boolean nor(long a, long b)  { return (a | b) == 0L; }
public static boolean nand(long a, long b) { return (a & b) == 0L; }
```

**Why:** These are needed for counter-based gating patterns and composite absence logic. Two lines, zero performance cost.

### 1.4 Audit and eliminate unnecessary method redirections in PR

**Comparison:** Performance Principles (item 6); Dimension 4 (Inlining depth)
**Instructions:** P2 (minimum dispatch), P9 (inlining depth ≤ 9)

**What:** Walk the hot path and identify any method whose sole purpose is to forward to another method with the same or trivially transformed parameters. Inline or remove.

**Specific targets to check:**
- `Sequence.next()` → `controller.next()` — if DefaultController is the only controller, this is a redirect. But with LoopController restored, this dispatch is necessary. Keep.
- `Sequencer.start()` → creates memory, calls `sequence.start()` — legitimate orchestration, not a redirect.
- Any getter chains on the hot path: `memory.getSequencerMemory().getSequencer()` — three virtual calls to reach the sequencer. Consider caching the sequencer reference in SequenceMemory directly.

**Design for sequencer reference caching:**
```
SequenceMemory: add field `Sequencer sequencer` (set at creation)
LogicGate.consume → ... → TerminatingSignalProcessor → memory.getSequence().next()
  (This path is already 1 virtual dispatch. Good.)

ConditionalSignalCounter.consume → memory.getSequencer().fail()
  Original: memory.getSequencerMemory().getSequencer().fail()  — 2 virtual calls
  Optimised: memory.getSequencer().fail()  — 1 virtual call (cache ref)
```

---

## Phase 2: Signal Processing Capability Restoration

### 2.1 Restore ConditionalSignalCounter — REDESIGNED for zero-allocation

**Comparison:** Section 3.2 (Capabilities Removed, item 6); Section 2.1 (ConditionalSignalCounter verdict: CAPABILITY REMOVED)
**Instructions:** P1 (zero allocation), P3 (register-indexed primitives), P6 (final fields), P13 (capability completeness)

**Files:**
- `drools-base/.../signalprocessors/ConditionalSignalCounter.java` (restore)
- `drools-base/.../Sequence.java` — SequenceMemory (add `long[] counterMemories`, `boolean[] counterMatched`)

**What:** Bring back count-based signal gating ("fire after exactly N matches", "fire after at least N occurrences") but fix the original's per-event lambda allocation.

**Original's flaw:** `consume()` created `(SignalStatus status) -> output.consume(signalBitIndex, status, memory, vr)` on every signal — a `Consumer<SignalStatus>` lambda allocation on the hot path.

**Redesigned consume() — zero allocation:**
```java
public void consume(int signalBitIndex, SequenceMemory memory, ValueResolver vr) {
    long newCount = ++memory.getCounterMemories()[counterIndex];
    boolean matched = constraint.test(newCount);
    boolean wasMatched = memory.isCounterMatched(counterIndex);
    
    if (matched && !wasMatched) {
        memory.setCounterMatched(counterIndex, true);
        output.consume(this.outputBitIndex, memory, vr);  // DIRECT CALL — no lambda
    } else if (!matched && wasMatched) {
        memory.setCounterMatched(counterIndex, false);
        memory.getSequence().fail(memory, vr);  // DIRECT CALL — no lambda
    }
    // else: no state change, no propagation
}
```

**Key changes from original:**
- No `Consumer<SignalStatus>` wrapper — direct call to `output.consume()`
- No `SignalStatus` parameter — uses `boolean[] counterMatched` (matches PR's approach)
- Counter memory remains `long[]` register-indexed (preserved)
- `LongPredicate constraint` set once at construction (preserved)
- Static predicates `ONE`, `NONE`, `ANY` made `static final` (original had them as instance fields)

**SequenceMemory additions:**
```java
private long[] counterMemories;      // null when no counters — lazy
private boolean[] counterMatched;    // null when no counters — lazy

// Sized at creation based on counter count, like original
// but using boolean[] instead of SignalStatus[]
```

**Performance vs original:** Better — same counter logic, zero per-event lambda allocation.
**Performance vs PR (no counters):** Identical hot path when counters are not configured — the counter is simply not in the signal chain.

**Counter reset on step deactivation:** When a step is deactivated (step transition or sequence restart), its counters must reset to zero. This matches the original's behaviour and ensures that counter state is per-step-activation, not cumulative across the sequence lifetime. For loops: each loop iteration starts with fresh counters. The reset happens in `SequenceMemory.resetLogicGateMemory(gateIndex)` — extend this to also reset `counterMemories[counterIndex]` and clear the counter's bit in `counterMatchedMask`.

### 2.2 Restore delay timer strategies

**Comparison:** Section 3.2 (Capabilities Removed, items 8-9); Section 2.1 (LogicGate.java — DelayFromActivatedTimer/DelayFromMatchTimer removed)
**Instructions:** P1 (zero allocation on hot path — timers are cold path), P5 (lazy allocation), P13 (capability completeness)

**File:** `drools-base/.../signalprocessors/LogicGate.java`

**What:** Restore `DelayFromActivatedTimer` and `DelayFromMatchTimer` using PR's cleaner `ValueResolver.TimerAction` pattern.

**DelayFromActivatedTimer:**
```java
static class DelayFromActivatedTimer implements PropagationTimer {
    private final Timer timer;
    
    void activated(LogicGate gate, int gateIndex, SequenceMemory memory, ValueResolver vr) {
        // Schedule timer — gate must match before deadline, but match is delayed until timer fires
        Trigger trigger = timer.createTrigger(vr.getTimerService().getCurrentTime(), null, null, null);
        LogicGateTimerJobContext ctx = new LogicGateTimerJobContext(vr, gate, memory, gateIndex);
        JobHandle jh = vr.getTimerService().scheduleJob(LogicGateJob.getInstance(), ctx, trigger);
        memory.setJobHandle(gateIndex, jh);
    }
    
    void matched(LogicGate gate, int gateIndex, SequenceMemory memory, ValueResolver vr) {
        // Gate matched — but DON'T propagate yet. Wait for timer.
        // Timer action will check matched state and propagate.
    }
    
    void deactivated(LogicGate gate, int gateIndex, SequenceMemory memory, ValueResolver vr) {
        memory.cancelJobHandle(gateIndex, vr);
        memory.clearJobHandle(gateIndex);
    }
}
```

**DelayFromMatchTimer:**
```java
static class DelayFromMatchTimer implements PropagationTimer {
    private final Timer timer;
    
    void activated(...) { /* no-op — wait for match */ }
    
    void matched(LogicGate gate, int gateIndex, SequenceMemory memory, ValueResolver vr) {
        // Gate matched — start delay timer. Propagation happens when timer fires.
        Trigger trigger = timer.createTrigger(vr.getTimerService().getCurrentTime(), null, null, null);
        LogicGateTimerJobContext ctx = new LogicGateTimerJobContext(vr, gate, memory, gateIndex);
        JobHandle jh = vr.getTimerService().scheduleJob(LogicGateJob.getInstance(), ctx, trigger);
        memory.setJobHandle(gateIndex, jh);
    }
    
    void deactivated(...) { memory.cancelJobHandle(gateIndex, vr); memory.clearJobHandle(gateIndex); }
}
```

**Timer action (unified for all timer types):**
```java
static class LogicGateTimerAction implements ValueResolver.TimerAction {
    void execute(ValueResolver vr) {
        if (memory.isLogicGateMatched(gateIndex)) {
            return;  // already advanced — monotonicity guard (from PR)
        }
        boolean matched = gate.getPredicate().test(
            memory.getLogicGateMemory()[gateIndex], gate.getAllMatched());
        if (matched) {
            gate.propagateMatch(memory, vr);  // delayed match fires now
        } else {
            gate.propagateFail(memory, vr);   // deadline expired without match
        }
    }
}
```

**Performance:** Same as PR's TimeoutTimer — no additional overhead. Timer action uses PR's monotonicity guard. No debug prints.

### 2.3 Pack gate and counter matched state into bitmasks

**Comparison:** New improvement — extends Section 3.4 item 1 (SignalStatus → boolean[]) further to bitmask
**Instructions:** P3 (register-indexed primitives), P4 (bitmask arithmetic)

**File:** `drools-base/.../Sequence.java` — SequenceMemory inner class

**What:** Replace `boolean[] gateMatched` with `long matchedMask`. Since gates are already bounded at 64 (the `allMatched` field uses `long`), gate matched state fits in a single long. Apply the same to counter matched state: `long counterMatchedMask`.

**Current (PR):**
```java
private boolean[] gateMatched;     // 1 byte per gate, separate array object
// isLogicGateMatched(i): return gateMatched[i];            — array bounds check + load
// setLogicGateMatched(i, true): gateMatched[i] = true;     — array bounds check + store
// reset: Arrays.fill(gateMatched, false);                  — loop over array
```

**Proposed:**
```java
private long matchedMask;           // 1 bit per gate, fits in a CPU register
private long counterMatchedMask;    // 1 bit per counter (when counters present)
// isLogicGateMatched(i): return (matchedMask & (1L << i)) != 0;    — AND + compare
// setLogicGateMatched(i, true): matchedMask |= (1L << i);          — OR
// setLogicGateMatched(i, false): matchedMask &= ~(1L << i);        — AND
// reset: matchedMask = 0L;                                         — single store
```

**Why this is better:**
- **Eliminates the `boolean[]` array entirely** — one fewer object reference in SequenceMemory, one fewer cache line to load
- **Fits in a CPU register** — the JIT can keep `matchedMask` in a register across the entire gate evaluation, avoiding memory reads
- **Reset is a single store** (`matchedMask = 0L`) vs `Arrays.fill(gateMatched, false)` which is a loop
- **Naturally extends the bitmask philosophy** — `matchedMask` aligns with `gateMemory` (long[]) and `allMatched` (long). The `boolean[]` was the last non-bitmask state in the gate evaluation path
- **Bounded at 64** — same as the existing `allMatched` bound. The bounds check in the LogicGate constructor (`if (totalInputs > Long.SIZE) throw`) already enforces this

**Performance impact:** Eliminates an array allocation per SequenceMemory, an array access per gate evaluation, and enables register-based tracking. The bitmask operations (`|`, `&`, `~`) are single CPU instructions.

---

## Phase 3: State Machine Capability Restoration

### 3.1 Restore sub-sequence stack in SequencerMemory

**Comparison:** Section 3.2 (Capabilities Removed, item 1); Section 2.2 (Sequencer/SequencerMemory — stack removed)
**Instructions:** P5 (lazy allocation), P12 (root vs sub-sequence), P13 (capability completeness), P14 (preserve per-filter-slot data model)

**Files:**
- `drools-base/.../SequencerMemory.java` (interface)
- `drools-core/.../SequencerMemoryImpl.java` (implementation)

**What:** Bring back `pushSequence()`, `popSequence()`, `getCurrentSequence()` alongside PR's `getOrCreateSequenceMemory()` and improved `match()`.

**Design:**
```java
interface SequencerMemory {
    void pushSequence(SequenceMemory sm);
    SequenceMemory popSequence();
    SequenceMemory getCurrentSequence();
    int getStackDepth();
    
    // PR additions — KEEP
    SequenceMemory getOrCreateSequenceMemory(Sequence seq, CircularArrayList<Object> data);
    CircularArrayList<Object> getData();
    void match(ValueResolver vr);  // PR's improved segment notification
}
```

**SequencerMemoryImpl:**
```java
// Stack: ArrayList<SequenceMemory> — same as original
private final ArrayList<SequenceMemory> sequenceStack = new ArrayList<>(4);  // initial capacity 4, avoids resize for typical depth

// Each sub-sequence gets its own SequenceMemory with its own data slots
// No shared event stream — PR's per-filter-slot model is cleaner
// Sub-sequence data isolation: each level's data is in its SequenceMemory.data

// match() — KEEP PR's full segment notification:
//   TupleFactory.createLeftTuple, addInsert, notifyRuleLinkSegment, forceFlush
```

**Data model reconciliation:** The original used a shared `CircularArrayList` with position bookmarking (`eventsStartPosition`, `addEmpty()`, `resetHeadByOffset()`). The PR uses per-filter-slot storage (`setData(filterIndex, handle)`). The PR's model is better — each SequenceMemory has its own data for consequence access. No shared stream needed. Each sub-sequence gets its own CircularArrayList. This eliminates the position bookmarking overhead entirely.

### 3.2 Restore SequenceStep

**Comparison:** Section 3.2 (Capabilities Removed, item 1); Section 2.3 (SequenceStep — REMOVED)
**Instructions:** P1 (zero allocation — reuse memory on re-activation), P5 (lazy allocation), P12 (root vs sub-sequence), P13 (capability completeness)

**File:** `drools-base/.../steps/SequenceStep.java`

**What:** Push sub-sequence onto stack on activate, pop on deactivate.

**Redesigned for PR's data model:**
```java
public class SequenceStep extends AbstractStep implements Step {
    private final Sequence childSequence;
    
    public void activate(SequenceMemory memory, ValueResolver vr) {
        SequencerMemory sm = memory.getSequencerMemory();
        // Each sub-sequence gets its own data slots — no shared stream bookmarking
        CircularArrayList<Object> childData = new CircularArrayList<>(Object.class,
            Math.max(childSequence.getFilterCount(), 4));
        SequenceMemory childMemory = sm.getOrCreateSequenceMemory(childSequence, childData);
        sm.pushSequence(childMemory);
        childSequence.start(childMemory, vr);
    }
    
    public void deactivate(SequenceMemory memory, ValueResolver vr) {
        SequencerMemory sm = memory.getSequencerMemory();
        sm.popSequence();
    }
}
```

**Performance vs original:** Better — no `addEmpty()` / `resetHeadByOffset()` overhead. Each sub-sequence has isolated data.

**Reuse on re-activation:** For sub-sequences inside loops, `activate()` is called on every loop iteration. The `getOrCreateSequenceMemory()` method must check whether a SequenceMemory already exists for this sub-sequence (from a previous iteration) and reuse it via `clearData()` rather than creating a new CircularArrayList each time. This prevents N allocations in an N-iteration loop. The "create" path runs only on first activation; subsequent activations hit the "get" path and call `clearData()` on the existing memory.

### 3.3 Restore LoopController

**Comparison:** Section 3.2 (Capabilities Removed, item 2); Section 2.2 (Sequence.java — LoopController removed)
**Instructions:** P11 (structural/modifier separation), P12 (root vs sub-sequence — stackDepth check), P13 (capability completeness)

**File:** `drools-base/.../Sequence.java`

**What:** Bring back loop-until-predicate on sequence completion.

**Design:**
```java
public static class LoopController implements SequenceController {
    private final Predicate<SequenceMemory> predicate;
    
    public void start(SequenceMemory memory, ValueResolver vr) {
        memory.setStep(0);
        memory.getSequence().getSteps()[0].activate(memory, vr);
    }
    
    public void next(SequenceMemory memory, ValueResolver vr) {
        // Same as DefaultController — advance or end
        DefaultController.getInstance().next(memory, vr);
    }
    
    public void end(SequenceMemory memory, ValueResolver vr) {
        int count = memory.getCount();
        memory.setCount(count + 1);
        if (predicate.test(memory)) {
            restart(memory, vr);
        } else {
            completeSequence(memory, vr);
        }
    }
    
    public void restart(SequenceMemory memory, ValueResolver vr) {
        Step[] steps = memory.getSequence().getSteps();
        steps[memory.getStep()].deactivate(memory, vr);
        memory.clearData();
        start(memory, vr);
    }
    
    private void completeSequence(SequenceMemory memory, ValueResolver vr) {
        SequencerMemory sm = memory.getSequencerMemory();
        if (sm.getStackDepth() > 1) {
            // Sub-sequence completing inside a parent:
            // pop this sequence and advance the parent's step.
            sm.popSequence();
            SequenceMemory parentMemory = sm.getCurrentSequence();
            parentMemory.getSequence().next(parentMemory, vr);
        } else {
            // Root sequence completing:
            // fire rule match (creates child tuple + segment notification).
            sm.match(vr);
        }
    }
}
```

**Why two completion paths:** `match()` creates a child tuple and notifies the Phreak segment — this fires rules. That is correct when a root-level sequence completes. But when a sub-sequence completes inside a parent, the parent should advance to its next step, not fire a rule. Calling `match()` from a sub-sequence would fire the rule prematurely. Calling `popSequence()` on a root sequence (stack depth 1) would underflow the stack. The `stackDepth > 1` check handles both cases correctly.

**Note:** `DefaultController.end()` needs the same two-path logic. Extract `completeSequence()` as a static utility or place it on `Sequence` itself so both controllers can call it without duplication.

**SequenceMemory additions:** Restore `int count` field with get/set. Register-style: single int, no object.

**Performance:** The `Predicate<SequenceMemory>` is set once at construction. The `test()` call is one virtual dispatch per loop iteration (not per event). The `stackDepth > 1` check is an int comparison — negligible. Acceptable.

### 3.4 Restore CompositeController

**Comparison:** Section 3.2 (Capabilities Removed, item 5); Section 2.2 (Sequence.java — CompositeController removed)
**Instructions:** P2 (minimum dispatch), P9 (inlining depth), P11 (structural/modifier separation), P13 (capability completeness)

**File:** `drools-base/.../Sequence.java`

**What:** Compose a structural controller with modifier controllers (e.g., Loop + Timeout).

**Design:**
```java
public static class CompositeController implements SequenceController {
    private final SequenceController primary;        // structural — owns step advancement
    private final SequenceController[] modifiers;    // behavioural — add timer/logging around advancement

    public void start(SequenceMemory m, ValueResolver vr) {
        primary.start(m, vr);                        // primary first: sets up step state
        for (int i = 0; i < modifiers.length; i++) modifiers[i].start(m, vr);  // modifiers after: schedule timers on new state
    }

    public void next(SequenceMemory m, ValueResolver vr) {
        primary.next(m, vr);                         // ONLY the primary advances steps
        // Modifiers do NOT participate in next() — they don't own step advancement
    }

    public void end(SequenceMemory m, ValueResolver vr) {
        for (int i = 0; i < modifiers.length; i++) modifiers[i].end(m, vr);  // modifiers first: cleanup timers
        primary.end(m, vr);                          // primary last: may pop stack or fire match
    }

    public void restart(SequenceMemory m, ValueResolver vr) {
        for (int i = 0; i < modifiers.length; i++) modifiers[i].restart(m, vr);  // modifiers first: cancel old timers
        primary.restart(m, vr);                      // primary last: reset step state
    }
}
```

**Structural vs Modifier controllers:**

Controllers fall into two categories with different lifecycle roles:

| Role | Who | Owns `next()` | Owns `end()` | Examples |
|------|-----|--------------|-------------|----------|
| **Primary (structural)** | Exactly one per composite | YES — decides how steps advance | YES — decides loop/pop/match on completion | `DefaultController`, `LoopController` |
| **Modifier (behavioural)** | Zero or more per composite | NO — does not touch step advancement | Cleanup only — cancels timers, clears state | `TimeoutController` |

**Why `next()` is primary-only:** If both LoopController and TimeoutController implemented `next()`, both would try to advance the step — the step would advance twice or the second call would hit an invalid state. Step advancement is a single atomic operation owned by exactly one controller.

**Why `end()` runs modifiers first:** When a sequence completes, modifiers must clean up (cancel timers, clear job handles) before the primary decides whether to loop, pop the sub-sequence stack, or fire a match. If the primary pops first and then a modifier tries to access the now-popped memory, it fails.

**Why `start()`/`restart()` runs primary first:** The primary sets up step state (step index, gate activation). Modifiers then schedule timers based on that new state. If a modifier scheduled a timer before the primary activated the step, the timer would reference stale state.

**Performance:** One direct call to primary (no array, no loop). Modifier array iteration with index (not for-each). Modifiers are typically 1 (TimeoutController). No allocation.

### 3.5 Restore onStart/onEnd callbacks on Sequence

**Comparison:** Section 3.2 (Capabilities Removed, item 10); Section 2.2 (Sequence.java — onStart/onEnd removed)
**Instructions:** P1 (lifecycle exception — not per-event), P6 (final fields), P13 (capability completeness)

**File:** `drools-base/.../Sequence.java`

**What:** `Consumer<SequenceMemory>` fields called once on sequence start and end.

```java
private Consumer<SequenceMemory> onStart;  // null by default — no overhead when unused
private Consumer<SequenceMemory> onEnd;

// In DefaultController.start():
if (sequence.onStart != null) sequence.onStart.accept(memory);

// In DefaultController.end():
if (sequence.onEnd != null) sequence.onEnd.accept(memory);
```

**Performance:** Null check + one virtual call per sequence activation/completion. Not on the per-event hot path. The Consumer is set at construction, not allocated per-event.

### 3.6 Restore ActionStep

**Comparison:** Section 3.2 (Capabilities Removed, item 3); Section 2.3 (ActionStep — REMOVED)
**Instructions:** P1 (lifecycle exception — Consumer set at construction), P6 (final fields), P13 (capability completeness)

**File:** `drools-base/.../steps/ActionStep.java`

```java
public class ActionStep extends AbstractStep implements Step {
    private final Consumer<SequenceMemory> action;  // set once at construction
    
    public void activate(SequenceMemory memory, ValueResolver vr) {
        action.accept(memory);
        memory.getSequence().next(memory, vr);  // auto-advance
    }
    
    public void deactivate(SequenceMemory memory, ValueResolver vr) { }
}
```

**Performance:** The Consumer is a construction-time reference, not per-event. ActionStep fires once per activation (it auto-advances). Not on the signal hot path.

### 3.7 Restore AggregatorStep

**Comparison:** Section 3.2 (Capabilities Removed, item 4); Section 2.3 (AggregatorStep — REMOVED)
**Instructions:** P12 (root vs sub-sequence), P13 (capability completeness)

**File:** `drools-base/.../steps/AggregatorStep.java`

```java
public class AggregatorStep extends SequenceStep implements Step {
    public AggregatorStep(Sequence parentSequence, Sequence childSequence, Consumer<SequenceMemory> onEnd) {
        super(parentSequence, childSequence);
        childSequence.setOnEnd(onEnd);
    }
}
```

**Performance:** Identical to SequenceStep — the onEnd callback is wired at construction.

### 3.8 Restore Step interface and StepFactory

**Comparison:** Section 3.2 (Capabilities Removed, items 3-4); Section 2.3 (Step interface — 3 of 4 step types removed)
**Instructions:** P6 (final fields), P15 (hardware-style — switch factory, no reflection)

**File:** `drools-base/.../steps/Step.java`

Restore `onFail()` method. Restore `StepFactory` with 4 step types via `StepFactoryType` enum. The factory's `createStep()` uses a switch — no reflection, no service loader.

### 3.9 Restore failure handling chain

**Comparison:** Section 2.3 (AbstractStep — failure handling chain removed)
**Instructions:** P15 (hardware-style — singleton handler, no allocation)

**File:** `drools-base/.../steps/AbstractStep.java`

Restore `StepFailureHandler` chain with `FailStackFailureHandler` singleton. This provides extensible failure handling without allocation — the handler is a singleton, the chain is set at construction.

---

## Phase 4: Architectural Alignment

These items ensure restored capabilities work with PR's new additions without tension.

### 4.1 VetoSignalProcessor + sub-sequences

**Comparison:** Section 3.4 item 9 (VetoSignalProcessor — KEEP) + Section 3.2 item 1 (sub-sequences — restore)
**Instructions:** P13 (capability completeness), P14 (preserve superior PR designs)

**Current PR:** VetoSignalProcessor calls `memory.getSequence().restart()` — restarts the current sequence.

**With sub-sequences:** This is already correct. `memory.getSequence()` returns the innermost active sequence (the one the veto gate belongs to). Restarting it restarts only that sub-sequence, not the root. No change needed.

### 4.2 Gate reversion + counters

**Comparison:** Section 3.4 item 8 (gate reversion — KEEP) + Section 3.2 item 6 (counters — restore)
**Instructions:** P13 (capability completeness), P14 (preserve superior PR designs)

**Question:** If a revertable gate (XOR) has a counter, should the counter decrement on reversion?

**Decision:** Counters are monotonic. The counter counts how many times a signal was received, not how many times it's currently active. Gate reversion clears the gate bit but does not decrement the counter. This is simpler, faster, and semantically cleaner — "this event happened 3 times" is a fact regardless of gate state.

**Implementation:** ConditionalSignalCounter does not implement `clearInputBit()`. If a revertable gate has a counter upstream, the counter's output bit in the gate is set/cleared by the gate's reversion logic, not by the counter.

### 4.3 Epoch guard + sub-sequence push

**Comparison:** Section 3.4 item 4 (epoch guard — KEEP) + Section 3.2 item 1 (sub-sequences — restore)
**Instructions:** P13 (capability completeness), P14 (preserve superior PR designs)

**Question:** When a gate match triggers a step transition that pushes a sub-sequence (SequenceStep), and the sub-sequence's first step registers new SignalAdapters on the same DynamicFilter — does the epoch guard correctly prevent the triggering event from re-firing into the new adapters?

**Answer:** Yes. The epoch guard increments `deliveryEpoch` at the start of `assertObject()`. New adapters registered during this delivery get the current epoch as their `registrationEpoch`. The guard skips adapters where `registrationEpoch >= startEpoch`. This works correctly regardless of stack depth.

### 4.4 Sequencer.populateSequences() — restore recursive walk

**Comparison:** Section 2.2 (Sequencer.java — populateSequences flattened to root only)
**Instructions:** P13 (capability completeness)

**File:** `drools-base/.../Sequencer.java`

The original recursively walked `SequenceStep` children to collect all sub-sequences for memory pre-allocation. Restore this — it's needed so `SequencerMemoryImpl` can pre-size its `SequenceMemory[]` array for all possible sub-sequences.

```java
private void populateSequences(Sequence sequence) {
    sequences[sequence.getSequenceIndex()] = sequence;
    for (Step step : sequence.getSteps()) {
        if (step instanceof SequenceStep) {
            populateSequences(((SequenceStep) step).getChildSequence());
        }
    }
}
```

**Performance:** Runs once at build time, not per-event. `instanceof` + cast on a small array is fine here.

### 4.5 Per-filter data model across sub-sequence boundaries

**Comparison:** Section 3.4 item 5 (per-filter-slot data — KEEP) + Section 3.2 item 1 (sub-sequences — restore)
**Instructions:** P14 (preserve superior PR designs)

**Design principle:** Each `SequenceMemory` has its own `CircularArrayList<Object> data` for per-filter-slot storage. When a consequence needs to access data from a parent sequence's step, it traverses the stack. This keeps data isolated per sequence level (no shared buffer corruption) while allowing cross-level access when explicitly needed.

### 4.6 DSL layer extensions for restored capabilities

**Comparison:** Section 3.3 item 10 (DSL/model layer — KEEP + extend); Section 2.5 (DSL is genuine new contribution)
**Instructions:** P13 (capability completeness), P14 (preserve superior PR designs — backward compatible)

**Backward compatibility:** The PR's DSL API (`PatternDSL.sequence()`) is already in use. All restored capabilities (sub-sequences, loops, counters, actions) must be ADDITIONS to the DSL, not changes to existing method signatures. Existing `sequence(name, step1, step2)` calls must continue to compile and behave identically without modification. New methods: `sequence(...).loop(predicate)`, `sequence(...).within(duration)` (already exists), `step(pattern).count(atLeast(3))`, `action(consumer)`, `subsequence(...)`.

**Files:** `drools-model/` and `drools-model-compiler/`

Extend `PatternDSL` to support:
- `sequence("name", step1, subsequence("sub", stepA, stepB), step3)` — sub-sequences
- `sequence("name", step1, step2).loop(predicate)` — loop controller
- `sequence("name", step1, step2).within(duration)` — timeout (already in PR)
- `step(pattern).count(atLeast(3))` — counter on a step's signal
- `action(consumer)` — action step
- `aggregator(subsequence, onEnd)` — aggregator step

Extend `KiePackagesBuilder` to translate these model objects into runtime Sequence/Step/Controller instances.

### 4.7 Move clearParentBit to SignalProcessor base class

**Comparison:** Section 3.4 item 8 (gate reversion — KEEP); eliminates instanceof from reversion path
**Instructions:** P2 (minimum dispatch — polymorphic over instanceof)

**File:** `drools-base/.../signalprocessors/SignalProcessor.java`, `LogicGateOutputSignalProcessor.java`, `LogicGate.java`

**What:** The PR's `LogicGate.consume()` uses `instanceof LogicGateOutputSignalProcessor` to check whether the output supports `clearParentBit()`. This is type-unsafe dispatch that should be polymorphic.

**Change:** Add `clearParentBit(SequenceMemory memory, ValueResolver vr)` as a default no-op method on `SignalProcessor`. Override in `LogicGateOutputSignalProcessor` with the actual implementation. Remove all `instanceof` checks in `LogicGate`.

**Why:** Eliminates `instanceof` + cast on the reversion path. Cleaner dispatch — the same polymorphic mechanism used for `consume()` now handles `clearParentBit()`. The default no-op has zero cost (JIT profiles it as monomorphic at most call sites and eliminates the call entirely).

---

## Phase 5: Performance Validation

### 5.1 Hot path object creation audit

**Comparison:** Section 3.1 (Metal-to-Meta Fidelity — all patterns); Hard Rule 1
**Instructions:** G2 (allocation audit), G4 (17-dimension verification)

Walk every method on the signal dispatch path and verify zero allocations:

```
AlphaAdapter.assertObject(handle, ctx, wm)
  └→ DynamicFilter.assertObject(handle, memory, vr)
       ├→ constraint.isAllowed(handle, vr)         — alpha: no alloc
       │  OR test(handle, memory, vr)               — beta: cached ContextEntry (Phase 1.2)
       └→ SignalAdapter.receive(handle, memory, vr)
            ├→ memory.setData(filterIndex, handle)   — array write, no alloc
            └→ output.consume(signalBitIndex, memory, vr)
                 ├→ [ConditionalSignalCounter.consume] — counter increment + predicate test, no alloc
                 └→ LogicGate.consume(bitIndex, memory, vr)
                      ├→ bitmask OR on long[]          — primitive, no alloc
                      ├→ predicate.test(matched, all)  — static method, no alloc
                      └→ output.consume(memory, vr)
                           ├→ [LogicGateOutputSignalProcessor] — unrolled switch, no alloc
                           └→ TerminatingSignalProcessor.consume(memory, vr)
                                └→ sequence.next(memory, vr)
                                     └→ controller.next(memory, vr)
                                          ├→ steps[i].deactivate() — array nulling, no alloc
                                          └→ steps[i+1].activate() — links existing adapter objects
```

**Every node: zero allocation.** Verified.

### 5.2 Virtual dispatch count on hot path

| Call | Type | Avoidable? |
|------|------|-----------|
| `SignalAdapter.receive()` | Concrete (not abstract) | N/A |
| `output.consume()` (adapter → gate or counter) | Virtual (SignalProcessor) | No — counter/gate dispatch |
| `constraint.test()` on counter | Virtual (LongPredicate) | No — predicate varies |
| `predicate.test()` on gate | Virtual (LongBiPredicate) | No — gate function varies |
| `output.consume()` (gate → terminating or parent) | Virtual (SignalProcessor) | No — output varies |
| `controller.next()` | Virtual (SequenceController) | No — controller varies |

**Total: 4-5 virtual dispatches** (depending on counter presence). The counter adds 1 virtual call (its LongPredicate test). This is acceptable — each dispatch is at a genuine polymorphism point.

### 5.3 Memory layout verification

| Structure | Type | Cache-friendly? |
|-----------|------|----------------|
| Gate memory | `long[]` contiguous | Yes |
| Gate matched flags | `long matchedMask` (single register) | Yes — fits in CPU register |
| Counter memory | `long[]` contiguous (or null) | Yes |
| Counter matched flags | `long counterMatchedMask` (single register, or 0L when no counters) | Yes — fits in CPU register |
| Signal adapters | `SignalAdapter[]` contiguous refs | Yes (refs contiguous, objects may scatter) |
| Job handles | `JobHandle[]` contiguous refs (lazy) | Yes |
| CircularArrayList backing | `Object[]` with `& mask` | Yes |

### 5.4 Comparison vs original performance characteristics

| Metric | Original | Restored Plan | Delta |
|--------|----------|--------------|-------|
| Allocs per signal (no counter) | 0 | 0 | Same |
| Allocs per signal (with counter) | 1 (Consumer lambda) | 0 | **Better** |
| Virtual dispatches (no counter) | 3 | 3 | Same |
| Virtual dispatches (with counter) | 4 + lambda dispatch | 4 | **Better** |
| Gate status storage | SignalStatus[] (enum refs, 4+ bytes each) | `long matchedMask` (1 bit each, fits CPU register — Phase 2.3) | **Better** |
| CircularArrayList modulo | `%` operator | `& mask` (power-of-2) | **Better** |
| LogicGateOutputSignalProcessor | Unrolled switch 1-4 | Unrolled switch 1-4 | Same |
| Beta constraint eval | N/A (alpha only) | Cached ContextEntry | N/A (new capability) |
| Sub-sequence data | Shared stream + bookmarking | Isolated per-SequenceMemory | **Better** |
| Debug I/O on hot path | System.out.println in multiple places | None | **Better** |
| `populateLogicGates()` | `Arrays.stream().forEach()` | for-loop | **Better** |

**Net result: strictly better than the original on every measurable dimension.**

### 5.5 Throughput and latency benchmarks

**What:** Zero-allocation validation (5.1) proves the absence of allocation, but doesn't prove throughput. Add JMH microbenchmarks measuring:

- **Signal throughput:** events/second through the full path (AlphaAdapter.assertObject → sequence completion). Measure on a 3-step AND sequence with 3 filters.
- **Step transition latency:** nanoseconds per step advancement (deactivate old + activate new). Measure on a 5-step sequence.
- **Sub-sequence overhead:** throughput delta with 1-level and 2-level sub-sequences vs flat sequence.
- **Loop overhead:** throughput of a 100-iteration loop vs 100 sequential steps.
- **Counter overhead:** throughput delta with ConditionalSignalCounter in the signal path vs without.

**Baseline:** Measure on the PR codebase (before restoration) to establish the reference. Each phase must be ≥ baseline throughput. Regressions block the phase.

**Method:** JMH `@Benchmark` methods in a dedicated `drools-benchmarks` module or as a test-scoped benchmark in `drools-test-coverage`.

---

## Phase 6: Beyond the Original — CPU, Cache, JIT, and Object Layout Improvements

These are improvements over BOTH implementations. New optimisations that push the metal-to-meta philosophy further — not just cache, but JIT compilation behaviour, branch prediction, inlining depth, and constant folding.

### 6.1 Replace DynamicFilter's linked-list adapter iteration with bitmask dispatch

**Comparison:** New improvement — Section 3.1 notes linked-list adapter chain is "Preserved" but should be improved
**Instructions:** P4 (bitmask arithmetic), P10 (no linked lists)

**Current (both implementations):** DynamicFilter iterates active SignalAdapters via a linked list (`AbstractLinkedListNode<SignalAdapter>`). Each `getNext()` chases a pointer to a potentially distant memory location. Linked list traversal is the **worst possible pattern for CPU cache** — every node can be in a different cache line, causing a cache miss per adapter.

**Proposed: Bitmask-indexed adapter dispatch.**

Each DynamicFilter maintains a `long activeAdapters` bitmask where bit N means adapter N is active. SignalAdapters are stored in a flat `SignalAdapter[]` array. Iteration uses bit-twiddling:

```java
public void assertObject(InternalFactHandle handle, SequenceMemory memory, ValueResolver vr) {
    if (!constraint.isAllowed(handle, vr)) return;
    
    int startEpoch = ++deliveryEpoch;  // PR's epoch guard — keep
    
    long active = this.activeAdapters;
    while (active != 0L) {
        int idx = Long.numberOfTrailingZeros(active);
        SignalAdapter adapter = adapters[idx];
        if (adapter.getRegistrationEpoch() - startEpoch < 0) {  // epoch guard
            adapter.receive(handle, memory, vr);
        }
        active &= active - 1;  // clear lowest set bit
    }
}

// Activate/deactivate are bitmask operations:
public void activateAdapter(int index)   { activeAdapters |= (1L << index); }
public void deactivateAdapter(int index) { activeAdapters &= ~(1L << index); }
```

**Why this is better:**
- **Zero pointer chasing.** The `adapters[]` array is a contiguous block. The CPU prefetcher handles sequential array access.
- **No linked-list node overhead.** Each `AbstractLinkedListNode` adds `prev`/`next` pointer fields (16 bytes) to every SignalAdapter. Removing the linked-list base eliminates that overhead.
- **Activate/deactivate are O(1) bitmask ops** instead of linked-list insert/remove (which also involve pointer writes that can dirty cache lines).
- **`Long.numberOfTrailingZeros`** compiles to a single CPU instruction (`tzcnt` on x86, `rbit + clz` on ARM). The `active &= active - 1` (clear lowest bit) is one instruction.
- **Branch-prediction-friendly.** The `while (active != 0L)` loop iteration count is known to the CPU predictor after the first few iterations — far better than chasing `next != null` through scattered memory.
- **Bounded at 64 adapters per filter** — same bound as the existing `long` bitmask for gate inputs. This is a natural fit.

**Impact:** This eliminates the single worst cache-behaviour pattern in the entire signal path. Every other structure (gate memory, matched flags, counter memory) is already array-indexed. The DynamicFilter adapter list is the last linked-list in the hot path.

### 6.2 Hot-field ordering on LogicGate

Java lays out object fields by type (longs first, then ints, then references, then booleans). Within the same type, the JVM picks an order. We can't control exact layout, but we can influence it by keeping hot fields in the same type group.

**LogicGate hot fields** (accessed on every consume):
- `int gateIndex` — index into register arrays
- `long allMatched` — comparison target for predicate
- `LongBiPredicate predicate` — gate function
- `SignalProcessor output` — downstream propagation

**LogicGate cold fields** (accessed only during activate/deactivate/reset):
- `int[] filterIndexes`
- `int[] signalAdapterIndexes`
- `PropagationTimer timer`
- `boolean statusCanRevert`
- `SignalProcessor reversionOutput`

**Recommendation:** Declare hot fields first in the class. While Java doesn't guarantee field ordering, HotSpot's default layout algorithm processes fields in declaration order within each size class. Hot fields declared first are more likely to land in the same cache line.

```java
public class LogicGate extends SignalProcessor {
    // HOT — accessed on every signal (target: fit in 1-2 cache lines = 128 bytes)
    private final int gateIndex;         // 4 bytes
    private final long allMatched;       // 8 bytes
    private final LongBiPredicate predicate;    // 4 bytes (compressed oop)
    private final SignalProcessor output;        // 4 bytes (compressed oop)
    
    // WARM — accessed during step transitions
    private final int[] filterIndexes;           // 4 bytes ref
    private final int[] signalAdapterIndexes;    // 4 bytes ref
    private final int totalInputs;               // 4 bytes
    
    // COLD — accessed only for timers/reversion (optional features)
    private final PropagationTimer timer;        // 4 bytes ref
    private final boolean statusCanRevert;       // 1 byte
    private final SignalProcessor reversionOutput;  // 4 bytes ref
    ...
}
```

With compressed oops (default on <32GB heaps): object header = 12 bytes, hot fields = 20 bytes → **32 bytes total for the hot region.** Fits in half a cache line. Two LogicGates from the same step could share a cache line.

### 6.3 Make SignalAdapter.receive() and DynamicFilter fields final

The JIT inlines `final` methods aggressively and hoists `final` field reads out of loops. All fields on SignalAdapter that are set at construction should be `final`:

```java
public class SignalAdapter {
    private final SignalProcessor output;    // final — JIT can inline the consume() call
    private final int signalBitIndex;        // final — JIT can treat as constant
    private final int filterIndex;           // final — JIT can treat as constant
    private final int registrationEpoch;     // final — set once at activation
    ...
}
```

Same for LogicGate, TerminatingSignalProcessor, ConditionalSignalCounter — mark every construction-time field `final`. This is free performance from the JIT's perspective.

### 6.4 Struct-of-arrays for SequenceMemory register files

**Post-Phase 2.3 layout:** After Phase 2.3 packs gate/counter matched state into bitmasks, SequenceMemory's register files are:
```java
long[] gateMemory;        // gate bitmask state — one long per gate
long matchedMask;         // gate matched flags — one bit per gate (was boolean[])
long[] counterMemories;   // counter values (when present)
long counterMatchedMask;  // counter matched flags — one bit per counter (when present)
```

The `matchedMask` and `counterMatchedMask` are single longs that fit in CPU registers. The only remaining array accesses are `gateMemory[gateIndex]` and `counterMemories[counterIndex]`. These are accessed one element at a time (one gate per signal, not striding), so the struct-of-arrays vs array-of-structs tradeoff doesn't apply.

If we packed `{long gateMemory, long matchedMask}` into a struct, we'd read both from the same cache line — but `matchedMask` is already a register-width value that the JIT keeps in a register. And Java doesn't have value types that inline into arrays (until Valhalla). A `GateState[]` would be an array of heap pointers — worse than primitive arrays + register longs.

**Verdict:** Keep the current layout. `long[]` for per-gate state, `long` scalars for matched masks. This is optimal for Java's memory model.

### 6.5 Pre-compute signalBitMask to avoid shift on every signal

**⚠ Signature change — this phase modifies the `SignalProcessor` abstract method and all implementations written in earlier phases. This is intentional: earlier phases establish functionality with the simpler `int signalBitIndex` parameter; this phase optimises the hot path by switching to a pre-computed `long signalBitMask`.**

**Current:** Every `consume()` computes `1L << (signalBitIndex - 1)` — a subtract + variable shift.

**Proposed:** Pre-compute the bitmask at construction time in `SignalAdapter`:

```java
public class SignalAdapter {
    private final int signalBitIndex;    // kept for identity, diagnostics, and clearInputBit
    private final long signalBitMask;    // = 1L << (signalBitIndex - 1), used on the hot path
}
```

Then change the `SignalProcessor` abstract method signature:

```java
// Before (Phases 1-3 use this):
public abstract void consume(int signalBitIndex, SequenceMemory memory, ValueResolver vr);

// After (this phase changes it to):
public abstract void consume(long signalBitMask, SequenceMemory memory, ValueResolver vr);
```

In `SignalAdapter.receive()`, pass the pre-computed mask:
```java
output.consume(signalBitMask, memory, vr);  // was: output.consume(signalBitIndex, memory, vr)
```

In `LogicGate.consume()`:
```java
// Before: long currentMatched = gateMemory[gateIndex] | (1L << (signalBitIndex - 1));
// After:  long currentMatched = gateMemory[gateIndex] | signalBitMask;
```

**Affected classes (all must be updated when this phase is applied):**

| Class | Change |
|-------|--------|
| `SignalProcessor` (base) | Abstract method signature: `int` → `long` |
| `LogicGate` | `consume()`: use mask directly instead of computing shift |
| `ConditionalSignalCounter` | `consume()`: parameter type change, pass mask to downstream `output.consume()` |
| `LogicGateOutputSignalProcessor` | `consume()`: parameter type change in unrolled switch — each `gate.consume(indexN, ...)` becomes `gate.consume(maskN, ...)` where `maskN` is pre-computed from `SignalIndex` |
| `TerminatingSignalProcessor` | `consume()`: parameter type change (parameter unused — just signature alignment) |
| `VetoSignalProcessor` | `consume()`: parameter type change (parameter unused — just signature alignment) |
| `LogicGateOutputSignalProcessor` fields | `index1`-`index4` change from `int` to `long` (pre-computed masks), or store `SignalIndex` and extract mask |

**Note on `clearInputBit()`:** The `clearInputBit()` method and `clearParentBit()` on `LogicGateOutputSignalProcessor` still need the bit INDEX (not mask) to clear a specific bit via `~(1L << (bitIndex - 1))`. Keep the `int signalBitIndex` on `SignalAdapter` and in `SignalIndex` for these paths. The mask is for the forward (set-bit) hot path only.

**Impact:** Eliminates one subtract + variable shift per signal. The variable shift (`<<` with a non-constant operand) is 1-3 cycles on x86 (uses the barrel shifter). The OR with a pre-computed constant is free — it merges with the load. This is micro-optimisation, but it's on the hottest path in the system and costs nothing in memory (the `long signalBitMask` adds 8 bytes per adapter alongside the existing `int signalBitIndex`).

### 6.6 Eliminate per-signal SequenceMemory.getLogicGateMemory() calls

**Current pattern in LogicGate.consume():**
```java
long[] mem = memory.getLogicGateMemory();  // virtual call to getter
```

This is called on every signal. The getter returns a field. The JIT can inline this, but only if it has type profile data and the method is monomorphic. Since `SequenceMemory` is a concrete inner class (not an interface), this should inline. But we can help by:

1. Making `getLogicGateMemory()` `final` (if the class isn't final already)
2. Or: making `gateMemory` package-private and accessing directly from LogicGate (which is in the same package)

The second option eliminates the method call entirely at the bytecode level — no inlining required.

```java
// In SequenceMemory (same package as LogicGate):
long[] gateMemory;      // package-private, not private
boolean[] gateMatched;  // package-private

// In LogicGate.consume():
long currentMatched = memory.gateMemory[gateIndex] | signalBitMask;  // direct field access
```

**Impact:** Removes one method call frame from the hot path. Saves ~2ns per signal (method dispatch overhead even when inlined has entry/exit bookkeeping at the bytecode level).

### 6.7 Avoid activeFilters array re-read in SequenceNode.AlphaAdapter

**Current (PR):**
```java
public void assertObject(InternalFactHandle handle, PropagationContext ctx, ReteEvaluator re) {
    // For each memory that has this adapter active...
    // iterates nodeMemory's left tuple memory, then for each tuple's sequence memory,
    // calls filter.assertObject
}
```

If the AlphaAdapter serves multiple SequenceMemory instances (multiple left tuples), it iterates the left tuple memory. Each iteration accesses the DynamicFilter chain. The `activeFilters` array on SequenceNodeMemory is read per tuple.

**Recommendation:** Cache the `activeFilters` reference in a local variable before the tuple loop:
```java
DynamicFilter[] filters = nodeMemory.getActiveFilters(adapterIndex);
// ... iterate tuples, using `filters` reference
```

This avoids re-reading the array reference from the memory object on each iteration. Minor, but on the right path.

### 6.8 JIT-friendly branching — common case first, early return

**Current (PR) LogicGate.consume():**
```java
long currentMatched = gateMemory[gateIndex] | signalBitMask;
gateMemory[gateIndex] = currentMatched;
if (predicate.test(currentMatched, allMatched)) {
    // gate matched — propagation logic
}
```

Most signals do NOT complete a gate (most events don't satisfy all conditions). The `predicate.test()` returns `false` on the majority of calls. But the branch structure puts the rare case (match) in the if-body and falls through on no-match.

**Proposed: Invert the branch for the JIT's branch profiler:**
```java
long currentMatched = gateMemory[gateIndex] | signalBitMask;
gateMemory[gateIndex] = currentMatched;

if (!predicate.test(currentMatched, allMatched)) {
    return;  // common case: no match — early return, fall-through position
}
// rare case: gate matched — propagation
boolean wasMatched = memory.gateMatched[gateIndex];
if (wasMatched) return;  // already matched — monotonicity guard
memory.gateMatched[gateIndex] = true;
output.consume(memory, vr);
```

**Why:** HotSpot's C2 compiler profiles branch taken/not-taken ratios. Branches that are almost always taken (the `return` path) get the fall-through position in the generated machine code. The CPU's branch predictor learns this pattern. Putting the common case as an early return also reduces the method's live register set for the rare propagation path — the JIT can allocate registers more efficiently for the infrequent case.

### 6.9 Monomorphic call site preservation — document and enforce

The JIT aggressively inlines monomorphic call sites (where only one type is ever seen). Bimorphic sites (2 types) get a type-check + inline for the common type. Megamorphic sites (3+ types) fall back to vtable dispatch — no inlining.

**Current call site analysis on the signal hot path:**

| Call Site | Types Seen | JIT Behaviour |
|-----------|-----------|---------------|
| `adapter.receive()` | SignalAdapter (concrete) | Monomorphic — **inlined** |
| `output.consume()` in SignalAdapter | LogicGate OR ConditionalSignalCounter | Bimorphic — **type-check + inline common** |
| `predicate.test()` in LogicGate | Gates::and / Gates::or / Gates::xor / Gates::xnor | Megamorphic per JVM, BUT: each gate instance always uses the same predicate, so per-call-site it's monomorphic — **inlined** |
| `output.consume()` in LogicGate | TerminatingSignalProcessor OR LogicGateOutputSignalProcessor OR VetoSignalProcessor | Trimorphic — **vtable dispatch** |
| `controller.next()` in Sequence | DefaultController OR LoopController OR TimeoutController OR CompositeController | Varies per sequence — **typically monomorphic per instance** |

**Critical insight:** The `output.consume()` call site in LogicGate is the only megamorphic site on the entire hot path. This is because a LogicGate's output field can be any of 3+ SignalProcessor subtypes, and different gates in the same step have different output types.

**Mitigation options:**
1. **Type-check fast path:** If we know that TerminatingSignalProcessor is by far the most common output (leaf gates), we could add a fast path:
   ```java
   if (output == TerminatingSignalProcessor.MATCH) {
       output.consume(memory, vr);  // JIT sees monomorphic here
   } else {
       output.consume(memory, vr);  // separate call site for the polymorphic case
   }
   ```
   Two call sites → each can be profiled independently. The first is always monomorphic.

2. **Accept it.** Vtable dispatch is ~5ns. On a modern CPU with branch-target cache (BTB), the indirect call is predicted after the first miss. For a hot loop processing many events through the same gate, the BTB entry persists. This is likely acceptable.

**Recommendation:** Accept it for now. Document that adding more SignalProcessor subtypes will degrade this call site further. If profiling shows this is a bottleneck, apply option 1.

### 6.10 Inlining depth budget — stay within JIT limits

HotSpot's default max inline depth is 9 levels (`-XX:MaxInlineLevel=9`). The signal path call depth:

```
1. AlphaAdapter.assertObject
2.   DynamicFilter.assertObject
3.     SignalAdapter.receive
4.       [ConditionalSignalCounter.consume]  — optional, adds 1 level
5.       LogicGate.consume
6.         output.consume (TerminatingSignalProcessor)
7.           Sequence.next → controller.next
8.             DefaultController.next
9.               step.deactivate / step.activate
```

**We're at 8-9 levels** (9 with counter). This is at the JIT's inlining limit. Every unnecessary method redirect pushes something out of the inlining window.

**Actions:**
- Phase 1.4 (method redirection audit) is critical — each eliminated redirect is a level back in the budget.
- If `controller.next()` simply delegates to DefaultController for the common case, the JIT can inline through. But if we add CompositeController wrapping, that's another level. CompositeController's `for` loop prevents inlining of the inner `controller.next()` call.
- **Consider: For CompositeController, unroll the first controller call and loop the rest.** The first controller is the structural one (Default/Loop); additional controllers are modifiers (Timeout). Unrolling the first keeps the structural path within the inlining budget.

### 6.11 final fields everywhere — enable constant folding and hoisting

Every field set once at construction time must be `final`. This is not just defensive programming — it has three concrete JIT effects:

1. **Constant folding:** The JIT treats `final` fields on objects reached through a chain of `final` references as constants. `gate.allMatched` where `gate` is a `final` field → the JIT can embed the constant value directly in generated machine code, eliminating the memory read entirely.

2. **Loop-invariant code motion:** The JIT can prove that a `final` field doesn't change between loop iterations, so it hoists the read above the loop. For the gate activation loop in LogicCircuitStep, `gates[i].gateIndex` read once and hoisted → one memory access instead of N.

3. **Memory barrier elimination:** On weakly-ordered architectures (ARM, RISC-V), `final` fields in constructors get a `StoreStore` barrier guarantee (JLS §17.5). The JIT can eliminate subsequent barriers for reads of these fields.

**Fields that MUST be final (currently may not be):**

| Class | Fields |
|-------|--------|
| LogicGate | `gateIndex`, `allMatched`, `predicate`, `output`, `timer`, `filterIndexes`, `signalAdapterIndexes`, `statusCanRevert`, `reversionOutput`, `totalInputs` |
| SignalAdapter | `output`, `signalBitIndex`, `signalBitMask` (new), `filterIndex`, `registrationEpoch` |
| ConditionalSignalCounter | `counterIndex`, `constraint`, `output`, `outputBitIndex` |
| TerminatingSignalProcessor | (singleton — all state is in the class, nothing instance-level) |
| VetoSignalProcessor | (singleton) |
| LogicGateOutputSignalProcessor | `gate1`-`gate4`, `index1`-`index4`, `signalIndexes`, `count` |
| DynamicFilter | `constraint`, `betaContextEntry` (Phase 1.2) |
| Sequence | `steps`, `controller`, `onStart`, `onEnd` |
| Step subtypes | `parentSequence`/`sequence`, `action` (ActionStep), `circuit` (LogicCircuitStep) |

### 6.12 Avoid accidental autoboxing on the hot path

Java silently boxes primitives when they're assigned to Object or passed to generic methods. Common traps:

- `CircularArrayList<Object>.put(index, factHandle)` — if factHandle is a primitive wrapper... no, `InternalFactHandle` is an interface. No boxing.
- `LongBiPredicate.test(long, long)` — primitive parameters. If this were `BiPredicate<Long, Long>`, every call would box two longs. The original correctly used a custom `LongBiPredicate` functional interface. **Keep this — do not replace with `BiPredicate`.**
- `LongPredicate.test(long)` on ConditionalSignalCounter — `java.util.function.LongPredicate`. Primitive specialised. Good.
- Counter memory: `long[] counterMemories` — primitive array. If this were `List<Long>`, every access would box/unbox. Keep as `long[]`.

**Rule:** No `java.util.function.Predicate<Long>`, `Function<Long, Long>`, or `Consumer<Long>` anywhere in the signal path. Use primitive-specialised variants (`LongPredicate`, `LongUnaryOperator`, custom `LongBiPredicate`).

### 6.13 Constraint evaluation: eliminate linear scan with tiered bitmask dispatch

**Comparison:** New improvement — addresses the linear scan through DynamicFilter chains identified during analysis

**The problem — two layers of linked-list pointer chasing:**

When an event arrives at an AlphaAdapter, there are two linear scans before it reaches the signal processing pipeline:

```
Layer 1: AlphaAdapter → iterate LinkedList<DynamicFilter> per adapter
  For each DynamicFilter:
    Layer 2: evaluate constraint.isAllowed(handle, vr)
      If matched → iterate LinkedList<SignalAdapter> per filter
        For each SignalAdapter: fire signal
```

Both layers use `AbstractLinkedListNode` with `getNext()` pointer chasing. Each `getNext()` is a potential L1 cache miss (~3-5ns on modern CPUs). With 5 active filters on one adapter, that's 5 pointer chases at Layer 1 alone — 15-25ns of pure memory latency before any constraint is even evaluated.

Phase 6.1 already replaces the SignalAdapter linked list (Layer 2) with bitmask iteration. This section addresses Layer 1 — the DynamicFilter chain — AND the constraint evaluation cost.

**Design principle: zero overhead at the small end, indexed dispatch at the large end.**

#### Tier 1: Replace DynamicFilter linked list with bitmask-indexed flat array

**Current:**
```java
// SequenceNodeMemory — per adapter, a linked list:
LinkedList<DynamicFilter>[] activeFilters;  // indexed by adapterIndex
```

**Proposed:**
```java
// SequenceNodeMemory — per adapter, a bitmask + flat array:
DynamicFilter[] filters;          // flat array, indexed by filterIndex (already exists)
long[] activeFilterMask;          // per adapterIndex: bitmask of which filterIndexes are active
int[][] adapterFilterIndexes;     // per adapterIndex: which filterIndexes this adapter owns
```

**Iteration becomes:**
```java
void assertObject(InternalFactHandle handle, int adapterIndex, SequenceNodeMemory mem) {
    long active = mem.activeFilterMask[adapterIndex];
    int[] filterIndexes = mem.adapterFilterIndexes[adapterIndex];
    
    while (active != 0L) {
        int pos = Long.numberOfTrailingZeros(active);
        DynamicFilter filter = mem.filters[filterIndexes[pos]];
        filter.assertObject(handle, memory, vr);
        active &= active - 1;
    }
}
```

**Activate/deactivate:**
```java
void activateFilter(int adapterIndex, int positionInAdapter) {
    activeFilterMask[adapterIndex] |= (1L << positionInAdapter);  // O(1) bitmask set
}
void deactivateFilter(int adapterIndex, int positionInAdapter) {
    activeFilterMask[adapterIndex] &= ~(1L << positionInAdapter); // O(1) bitmask clear
}
```

**Cost at small scale (1-3 filters):**
- 1 `Long.numberOfTrailingZeros` intrinsic per filter (~1 cycle)
- 1 array access per filter (contiguous, prefetcher handles it)
- 1 `active &= active - 1` per filter (~1 cycle)
- Total overhead vs current linked list: ~2 cycles per filter SAVED (no pointer chase)

**Cost at large scale (20 filters):**
- Same per-filter cost but filters are contiguous in `filters[]` array
- No pointer chasing = no cache misses between filters
- 20 filters × ~5ns pointer-chase saved = ~100ns saving per event

**Maintenance cost: ZERO.** Activate/deactivate are single bitmask operations. No linked-list insert/remove (which also dirty the prev/next pointer cache lines of adjacent nodes). The `filters[]` array and `adapterFilterIndexes[]` are static — built once at construction time, never modified.

#### Tier 2: Hash-indexed constraint pre-screening (optional, for large filter counts)

For adapters with many filters (5+), most constraint evaluations return false — the event only matches 1-2 filters out of 20. Can we avoid evaluating the other 18?

**Only for equality constraints on constant values** (the common CEP pattern: `event.type == "payment"`, `event.category == "fraud"`). Range constraints and beta constraints are not indexable.

**Static hash index built at construction time:**
```java
class ConstraintIndex {
    // Open-addressing hash table: hash(fieldValue) → filterPositionBitmask
    private final Object[] keys;        // indexed field values
    private final long[] masks;         // filter bitmask for each value
    private final int tableMask;        // power-of-2 mask for slot addressing
    private final ReadAccessor fieldExtractor;  // which field to index on
    
    long lookup(InternalFactHandle handle) {
        Object value = fieldExtractor.getValue(handle.getObject());
        int slot = (value.hashCode() & 0x7FFFFFFF) & tableMask;
        // Linear probing
        while (keys[slot] != null) {
            if (keys[slot].equals(value)) return masks[slot];
            slot = (slot + 1) & tableMask;
        }
        return 0L;  // no match — skip ALL indexed filters
    }
}
```

**Usage in assertObject:**
```java
void assertObject(InternalFactHandle handle, int adapterIndex, SequenceNodeMemory mem) {
    long active = mem.activeFilterMask[adapterIndex];
    
    // Pre-screen with hash index if available
    ConstraintIndex index = mem.constraintIndex[adapterIndex];
    if (index != null) {
        long candidates = index.lookup(handle);
        long indexed = index.getIndexedFilterMask();  // which filters are covered by the index
        long nonIndexed = active & ~indexed;          // filters NOT covered by index (must eval)
        active = (candidates & indexed & active) | nonIndexed;  // merge: indexed matches + non-indexed
    }
    
    // Evaluate remaining candidates
    int[] filterIndexes = mem.adapterFilterIndexes[adapterIndex];
    while (active != 0L) {
        int pos = Long.numberOfTrailingZeros(active);
        DynamicFilter filter = mem.filters[filterIndexes[pos]];
        filter.assertObject(handle, memory, vr);
        active &= active - 1;
    }
}
```

**Cost at small scale (1-3 filters):**
- `index` is null → one null check (~0 cycles with branch prediction) → skip entirely
- Falls through to Tier 1 bitmask iteration
- **Total overhead: one null-check. Near-zero.**

**Cost at large scale (20 filters, 15 indexable):**
- 1 field extraction (~5ns)
- 1 hash computation (~2ns)
- 1-2 probes in hash table (~10ns with potential cache miss on first probe, then sequential)
- 3 bitmask operations (AND, AND, OR) (~3ns)
- Result: 5 candidate filters instead of 20 → 15 constraint evaluations eliminated
- **At 10ns per constraint evaluation: ~150ns saved per event, minus ~20ns index cost = ~130ns net win**

**Cost at medium scale (5 filters):**
- Same hash lookup cost (~20ns)
- Saves 3-4 constraint evaluations (~30-40ns)
- **Net win: ~10-20ns.** Marginal but positive.

**Break-even point: ~4-5 indexable filters.** Below that, the hash lookup cost exceeds the savings. This is why the index is null for small filter counts — the threshold is set at construction time.

**Maintenance cost: ZERO.** The hash table is static (constraint values are constants). The `activeFilterMask` bitmask handles activation/deactivation. The AND with `active` automatically prunes inactive filters from the index result. No rebuild on step transitions.

#### Tier 3: What about range constraints?

Range constraints (`event.amount > 100`, `event.timestamp > cutoff`) are not equality-indexable. Options:

**Option A: Don't index them.** They fall into the `nonIndexed` bitmask and get evaluated linearly. For small counts of range constraints, this is fine.

**Option B: Sorted-threshold binary search.** If multiple filters constrain the same field with different thresholds, pre-sort the thresholds. Binary search gives O(log N) instead of O(N). Result is a bitmask of filters whose range includes the event's value.

```java
class RangeIndex {
    private final long[] thresholds;     // sorted threshold values
    private final long[] aboveMasks;     // cumulative bitmask: filters matching value >= threshold[i]
    
    long lookup(long value) {
        int pos = Arrays.binarySearch(thresholds, value);
        if (pos < 0) pos = -pos - 1;    // insertion point
        return pos < thresholds.length ? aboveMasks[pos] : 0L;
    }
}
```

**Recommendation: Start with Option A.** Range constraints are less common than equality constraints in CEP sequencing. Add Option B if profiling shows range constraints dominating a specific workload. The architecture supports it — just add another index type to the pre-screening step.

#### Tier 4: What about beta constraints?

Beta constraints reference tuple bindings (`event.customerId == tuple.customerId`). These can't be statically indexed because the comparison value changes per-tuple. They must be evaluated linearly.

But: they're already separated in the PR's DynamicFilter. The alpha-only path evaluates the constraint once and fans out. The beta path evaluates per-adapter. This is correct. No change needed.

#### Summary: scaling behaviour

| Active filters | Strategy | Per-event cost |
|---------------|----------|---------------|
| 1-3 | Bitmask iteration only (Tier 1) | 1-3 constraint evals + ~6ns bitmask ops |
| 4-8 | Bitmask + optional hash pre-screen (Tier 2) | 1 hash lookup + 1-3 constraint evals |
| 9-64 | Bitmask + hash pre-screen + range index (Tiers 1-3) | 1 hash + 1 binary search + 1-3 constraint evals |

**The key property: at every scale, the cost is proportional to the number of MATCHING filters, not the number of ACTIVE filters.** For 20 active filters where only 2 match, the cost is ~2 constraint evals + ~20ns index overhead, not 20 constraint evals.

### 6.14 GC pressure — validate zero-allocation invariant

Even with zero allocation on the hot path, GC behaviour matters:

**Young gen allocation rate during signal bursts:** If the signal path is truly allocation-free, the young generation allocation rate drops to zero during peak throughput. This means no minor GC pauses during event processing — the GC only triggers from other activity (rule consequences, timer scheduling, etc.). This is a measurable property.

**Card marking for generational barrier:** Every reference write (`obj.field = ref`) triggers a card table write if `obj` is in old gen and `ref` is in young gen. On the signal path, the writes are:
- `gateMemory[gateIndex] = currentMatched` — primitive long, **no card mark**
- `gateMatched[gateIndex] = true` — primitive boolean, **no card mark**
- `data.put(filterIndex, factHandle)` — Object[] write, **card mark if array is tenured**

The `data.put()` is the only reference write on the hot path. The `CircularArrayList`'s backing `Object[]` will tenure if the SequenceMemory is long-lived. Each `put()` will trigger a card dirty. This is a single write barrier per signal — acceptable, but worth knowing.

**Validation test:** Add a test that:
1. Warms up the JIT (10,000 signals)
2. Forces a full GC
3. Records `ThreadMXBean.getThreadAllocatedBytes()` before
4. Processes 100,000 signals
5. Records allocated bytes after
6. Asserts delta is zero (or within epsilon for JIT deopt artifacts)

This catches any accidental allocation introduced by future changes.

### 6.15 Instruction cache — keep hot methods small, factor cold paths

The L1 instruction cache on modern x86 is 32-64KB. The JIT-compiled signal path methods need to fit in I-cache for the CPU to avoid I-cache misses (which stall the pipeline ~10 cycles each).

**Hot methods that must stay small:**
- `DynamicFilter.assertObject()` — the entry point
- `SignalAdapter.receive()`
- `ConditionalSignalCounter.consume()`
- `LogicGate.consume()`
- `LogicGateOutputSignalProcessor.consume()`
- `TerminatingSignalProcessor.consume()`
- `Sequence.next()` / `DefaultController.next()`

**Cold code that should be factored out:**
- Timer scheduling logic in `LogicGate.activate()` — move to `private void scheduleTimer(...)` marked `@ForceInline`-exempt (or just trust the JIT to not inline cold paths)
- Error handling and bounds-check exceptions — the JIT naturally moves throw-paths to cold code regions
- Reset/cleanup logic in `deactivate()` — called once per step transition, not per signal
- Beta constraint evaluation path in `DynamicFilter` — only taken when declarations exist. Factor into a separate `private boolean testBeta(...)` method so the alpha-only path stays lean

**Principle:** The common (alpha-only, no-counter, gate-not-yet-matched) path through the signal chain should compile to <500 bytes of machine code total. This fits comfortably in L1 I-cache. Cold paths (timers, beta, counters, reversion) can spill to L2 — they're infrequent.

**Specific application — DynamicFilter.assertObject():** This method has two full iteration loops (alpha path and beta path) that share no code. Only one executes per filter. The cold one wastes I-cache space. Factor the beta path into a separate `private void assertObjectBeta(InternalFactHandle, int startEpoch, ValueResolver)` method. The JIT is less likely to inline the separate method into the alpha hot path, keeping the alpha path's compiled code smaller.

### 6.16 Branchless gate bit-set — eliminate branch on status check

**Current pattern in LogicGate.consume():**
```java
boolean wasMatched = memory.gateMatched[gateIndex];
if (wasMatched) return;  // branch: was this gate already matched?
```

This branch is taken rarely (gates are matched once per step). But the branch predictor learns from the whole program, not just this site. If other code has similar-looking branches with different taken rates, the predictor can pollute.

**Branchless alternative using bitwise OR of the matched-status check into the propagation decision:**

Actually, the branch here is already well-predicted (almost always not-taken) and the early return keeps the method small. Branchless would add complexity without measurable gain. **Keep the branch** — the JIT handles this well.

**Where branchless DOES help:** The `active &= active - 1` pattern in Phase 6.1's bitmask adapter iteration is inherently branchless for clearing bits. The `Long.numberOfTrailingZeros()` intrinsic is a single instruction. This is already the optimal pattern.

### 6.17 Object identity for singleton dispatch — avoid vtable

Singleton processors (`TerminatingSignalProcessor.MATCH`, `VetoSignalProcessor.INSTANCE`) are identity-comparable. When we know the output is a singleton, we can use `==` comparison instead of virtual dispatch:

```java
// In Sequence (called from TerminatingSignalProcessor):
// The controller.next() call is already the right level of dispatch.
// No additional optimisation needed here.
```

Actually, this is already the case — singletons are reached via `output.consume()` which is a virtual call. The JIT profiles the call site and if it's monomorphic (always TerminatingSignalProcessor), it devirtualises automatically. No manual `==` check needed.

**Where this DOES help: LogicGateOutputSignalProcessor dispatch.** If we restore the unrolled switch (Phase 1.1), the extracted `gate1`/`gate2` etc. fields are `final` → the JIT can devirtualise the `gate1.consume()` call per-field. This is better than an array where the type profile is shared across all elements.

### 6.18 False sharing prevention (future-proofing)

If the sequencing engine ever processes events from multiple threads (each thread handling a different left tuple / SequenceMemory), two SequenceMemory instances whose `gateMemory` arrays are adjacent in memory could false-share on the same cache line (64 bytes).

**Current risk: low.** SequenceMemory instances are created lazily per-tuple. The JVM allocates them on the TLAB (Thread-Local Allocation Buffer), so instances from the same thread are sequential but instances from different threads are on different TLABs — no false sharing.

**Future-proofing:** If multi-threaded event processing is added, consider `@Contended` annotation (JDK internal) on SequenceMemory or manual padding. For now: document the assumption that SequenceMemory is single-threaded per instance.

### 6.19 Cloning efficiency — flat arrays enable fast clone

The PR added `Sequence.clone()` (original returned null). With the flat-array register model, cloning a Sequence is efficient:

- `long[] gateMemory` → `System.arraycopy` (memcpy — single instruction for small arrays)
- `boolean[] gateMatched` → `System.arraycopy`
- `Step[]` → array clone (references only, Steps are immutable)
- `LogicGate[]` → array clone (references only, LogicGates are immutable after build)

No deep-copy of object graphs needed. The register model makes cloning O(array-size) with no recursion. This is a hidden benefit of the metal-to-meta approach — data layout designed for hardware operations (memcpy, bitmask) also makes lifecycle operations (clone, reset, serialise) trivial.

---

## Phase 7: API, UX, and Design Improvements

Performance-neutral improvements to readability, maintainability, and the developer experience of configuring and using the sequencing engine.

### 7.1 LogicGate builder — replace error-prone constructor

**Comparison:** New improvement — not a comparison finding
**Instructions:** P6 (final fields — builder produces immutable object), P15 (hardware-style — builder is construction-time only)

**Current constructor:**
```java
new LogicGate(gateIndex, totalInputs, predicate, output, timer,
    filterIndexes, signalAdapterIndexes, reversionOutput)
```

Eight positional parameters. Easy to swap `filterIndexes` and `signalAdapterIndexes`. No validation feedback at the point of error.

**Proposed builder:**
```java
LogicGate gate = LogicGate.builder(0)        // gateIndex
    .inputs(2)                                // totalInputs
    .function(Gates::and)                     // predicate
    .output(TerminatingSignalProcessor.MATCH) // output
    .filterBinding(0, 0)                      // filterIndex → signalAdapterIndex
    .filterBinding(1, 1)
    .timer(TimeoutTimer.of(Duration.ofSeconds(5)))
    .build();
```

The builder:
- Computes `allMatched` from `inputs()` — user doesn't manually compute `(1L << n) - 1`
- Allocates and fills `int[]` arrays from `filterBinding()` calls
- Validates at `build()`: inputs count matches filterBinding count, gateIndex ≥ 0, etc.
- Returns the same `LogicGate` with `final` fields — zero runtime overhead

**Performance impact:** None. The builder runs at construction time. The built `LogicGate` is identical to the hand-constructed one.

### 7.2 LogicCircuit builder — tree-structured composition

**Current wiring of composite gates:**
```java
// Inner gate: A or B
LogicGate inner = new LogicGate(1, 2, Gates::or, 
    new LogicGateOutputSignalProcessor(new SignalIndex(outerGate, 1)), ...);
// Outer gate: inner OR C
LogicGate outer = new LogicGate(0, 2, Gates::and, terminator, ...);
```

You must manually assign gate indices, compute bit positions for parent-child wiring, and construct `LogicGateOutputSignalProcessor` with the right `SignalIndex`. This is the most error-prone part of the entire API.

**Proposed circuit builder:**
```java
LogicCircuit circuit = LogicCircuit.builder()
    .gate(Gates::and)                           // root gate
        .input(filter(0))                       // root bit 0: direct from filter 0
        .input(gate(Gates::or)                  // root bit 1: sub-gate
            .input(filter(1))                   // sub-gate bit 0: filter 1
            .input(filter(2)))                  // sub-gate bit 1: filter 2
    .build();
```

The builder:
- Auto-assigns gate indices (depth-first)
- Auto-computes bit positions for parent-child wiring
- Auto-creates `LogicGateOutputSignalProcessor` instances with correct `SignalIndex` routing
- Auto-wires `TerminatingSignalProcessor.MATCH` to the root gate's output
- Returns `LogicGate[]` — the flat array the runtime uses

**Tree input reads like the logical expression:** `and(filter0, or(filter1, filter2))`. The wiring is derived, not manually specified.

### 7.3 Sequence builder — fluent step composition

**Current construction:**
```java
Step[] steps = new Step[] {
    Step.of(circuit1),
    Step.of(circuit2),
    Step.of(subSequence),
};
Sequence seq = new Sequence(0, steps, DefaultController.getInstance());
```

**Proposed builder:**
```java
Sequence seq = Sequence.builder("payment-flow")
    .step(circuit1)                              // step 0: logic circuit
    .step(circuit2)                              // step 1: logic circuit
    .step(subSequence)                           // step 2: sub-sequence
    .action(sm -> recordMetric(sm))              // step 3: action (auto-advances)
    .onStart(sm -> initState(sm))                // lifecycle callback
    .onEnd(sm -> finalise(sm))                   // lifecycle callback
    .loop(sm -> sm.getCount() < 3)               // repeat up to 3 times
    .within(Duration.ofSeconds(30))              // whole-sequence timeout
    .build();
```

The builder:
- Auto-assigns sequence index
- Creates appropriate `Step` subtypes from the input (LogicCircuit → LogicCircuitStep, Sequence → SequenceStep, Consumer → ActionStep)
- Composes controllers: `.loop()` + `.within()` → `CompositeController(LoopController, TimeoutController)`
- `.then()` alias for `.step()` for readability in chains

### 7.4 State machine lifecycle — explicit state documentation

The state machine has implicit states encoded as `int step` relative to `steps.length`. Document this explicitly:

```java
// In Sequence.java — state machine transitions:
//
//  ┌─────────┐     start()      ┌──────────────┐
//  │  IDLE   │ ───────────────→ │ step[0] ACTIVE│
//  └─────────┘                  └───────┬───────┘
//                                       │ gate matched
//                                       ▼
//                               ┌──────────────┐
//                               │step[N] ACTIVE │◄──┐
//                               └───────┬───────┘   │ loop restart
//                                       │            │
//                            ┌──────────┴──────────┐ │
//                            │                     │ │
//                      gate matched              veto/fail
//                            │                     │
//                            ▼                     ▼
//                    ┌──────────────┐      ┌──────────────┐
//                    │  COMPLETED   │      │step[0] ACTIVE│
//                    │ step==length │      │  (restart)   │──┘
//                    └──────────────┘      └──────────────┘
//
// IDLE:      step == -1 (or not yet started)
// ACTIVE:    0 <= step < steps.length
// COMPLETED: step == steps.length
```

This is a one-time comment — not runtime overhead. It makes the implicit encoding explicit for anyone reading the code.

### 7.5 Consistent naming — resolve original/PR inconsistencies

| Current | Proposed | Why |
|---------|----------|-----|
| `TerminatingSignalProcessor.MATCH` (PR) | `TerminatingSignalProcessor.INSTANCE` | "MATCH" implies it does matching. It doesn't — it terminates the signal chain by advancing the step. `INSTANCE` is neutral and matches the singleton pattern name. |
| `VetoSignalProcessor.INSTANCE` (PR) | Keep | Correct — it vetoes the current step |
| `consume()` on SignalProcessor | Keep | PR renamed from `propagate` — `consume` is better because the signal is consumed (processed and not passed through unchanged) |
| `gateMatched` (PR) in SequenceMemory | `isGateMatched` for the boolean method, `gateMatched` for the array field | Aligns with JavaBeans convention for boolean accessor |
| `getData()` / `setData()` (PR) in SequenceMemory | Keep | The PR's slot-indexed model is cleaner than the original's shared stream |
| `clearData()` (PR) | Keep | Needed for restart |

### 7.6 Step naming in DSL — human-readable step labels

**Current:** Steps are anonymous positional array elements.

**Proposed:** Optional step labels for diagnostics and debugging:
```java
Sequence.builder("payment-flow")
    .step("await-payment", circuit1)
    .step("validate", circuit2)
    .step("confirm", circuit3)
    .build();
```

Labels stored as `String[]` on Sequence — not on Step (Step is per-class, Sequence is per-instance). Used in `toString()`, logging, and error messages. No runtime cost on the signal path — labels are never read during signal processing.

### 7.7 Filter naming — connect filters to event types

**Current:** Filters are referenced by integer index. When debugging a gate with `filterIndexes = {0, 2, 5}`, you need to mentally map indices to event types.

**Proposed:** `DynamicFilterProto` stores an optional `String label` (the event type name or pattern description). Used in builder error messages and diagnostics. Not accessed during signal processing.

### 7.8 Error messages in builders — fail fast with context

All builders should validate constraints at `build()` time and throw `IllegalArgumentException` with contextual messages:

```
"LogicGate[0] in sequence 'payment-flow': totalInputs is 3 but only 2 filterBindings provided"
"Sequence 'payment-flow': LoopController predicate is null"
"LogicCircuit: sub-gate at bit 2 of root gate has 65 inputs — exceeds Long.SIZE (64)"
```

This makes misconfiguration diagnosable at build time, not at runtime as a silent wrong result.

### 7.9 Immutable gate topology — freeze after build

Once a Sequence is built, its entire gate topology (gates, circuits, steps, controllers) should be immutable. No setter on any gate field. The `final` field requirement (Phase 6.11) already enforces this at the Java level. The builder pattern (Phases 7.1-7.3) makes this natural — you can't modify what you built, you can only build a new one.

This is both a correctness guarantee (no accidental mutation during signal processing) and a JIT enabler (the JIT can treat the topology as constant).

### 7.10 Topology validation at build time

**Files:** Builders from Phases 7.1-7.3

**What:** The builders (LogicGate, LogicCircuit, Sequence) must validate structural invariants at `build()` time:

- **Cycle detection in gate graphs:** A gate whose output feeds (directly or transitively) back to its own input creates an infinite loop during signal processing. Walk the gate graph at build time and throw if a cycle is found.
- **Sub-sequence recursion:** A Sequence S that contains a SequenceStep that pushes S creates infinite stack growth. Walk the sub-sequence tree and throw if a cycle is found.
- **Unreachable steps:** A step that can never be activated because no gate in the previous step terminates to it. Walk the step array and warn (not throw — some steps may be activated programmatically).
- **Filter index bounds:** `filterIndex >= totalFilters` on any gate's filterIndexes array. Throw at build time with a contextual message naming the gate and the out-of-bounds index.
- **Gate input bounds:** `totalInputs > Long.SIZE` already checked by LogicGate constructor. Verify the builders also enforce this.

**Performance impact:** Zero — validation runs once at construction time. No runtime cost.

### 7.11 Thread-safety documentation

**What:** The sequencing engine assumes single-threaded access per SequenceMemory instance. This is not documented and not enforced.

**Add:**
- `@NotThreadSafe` annotation (or Javadoc `NOT THREAD SAFE`) on `SequenceMemory`, `SequencerMemoryImpl`, `DynamicFilter`, and `SequenceNodeMemory`
- Document in Sequence.java class-level Javadoc: "One SequenceMemory instance per left tuple. Concurrent access to the same SequenceMemory from multiple threads is not supported. For concurrent event processing, partition by left tuple — each partition gets its own SequenceMemory."
- The epoch guard (`deliveryEpoch`) is a plain field — it would race under concurrent access. The bitmask fields (`activeAdapters`, `activeFilterMask`, `matchedMask`) have the same property. Document these as "thread-confined to the evaluating thread."

**Performance impact:** Zero — documentation only.

---

## Implementation Order





Recommended execution sequence (dependencies flow downward):

```
Phase 1: Foundational Performance
  1.1 Unrolled switch restoration
  1.2 ContextEntry caching
  1.3 NOR/NAND gates
  1.4 Method redirection audit
       ↓
Phase 6a: JIT + Layout (independent of capability restoration)
  6.1  Bitmask adapter dispatch — SignalAdapter linked list → bitmask
  6.13 Bitmask filter dispatch — DynamicFilter linked list → bitmask (Tier 1)
  6.13 Hash-indexed constraint pre-screening (Tier 2, large filter counts)
  6.2  Hot-field ordering on LogicGate
  6.3  final fields on SignalAdapter, DynamicFilter
  6.5  Pre-computed signalBitMask
  6.6  Package-private register arrays
  6.8  Common-case-first branching in LogicGate
  6.11 final fields audit (all classes)
  6.12 Autoboxing audit
       ↓
Phase 2: Signal Processing Capability Restoration
  2.1 ConditionalSignalCounter (redesigned, zero-alloc)
  2.2 Delay timer strategies
       ↓
Phase 3: State Machine Capability Restoration
  3.1 Sub-sequence stack
  3.2 SequenceStep
  3.3 LoopController
  3.4 CompositeController
  3.5 onStart/onEnd callbacks
  3.6 ActionStep
  3.7 AggregatorStep
  3.8 Step interface + StepFactory
  3.9 Failure handling chain
       ↓
Phase 4: Architectural Alignment
  4.1-4.6 (can be done in parallel)
       ↓
Phase 6b: Advanced Performance (depends on restored features)
  6.10 Inlining depth audit (with CompositeController)
  6.9  Monomorphic call site documentation
  6.15 I-cache — factor cold paths
  6.14 GC zero-allocation validation test
  6.18 False sharing documentation
       ↓
Phase 7: API + UX (can overlap with Phase 6b)
  7.1 LogicGate builder
  7.2 LogicCircuit builder
  7.3 Sequence builder
  7.4 State machine lifecycle diagram
  7.5 Naming consistency pass
  7.6 Step labels
  7.7 Filter labels
  7.8 Builder error messages
  7.9 Immutability verification
       ↓
Phase 5: Final Performance Validation
  5.1 Hot path object creation audit
  5.2 Virtual dispatch count verification
  5.3 Memory layout verification
  5.4 Original-vs-restored performance comparison
  + Zero-allocation test (6.14)
  + I-cache size estimation
  + Inlining depth verification
       ↓
Phase 4.6: DSL Layer Extensions
  (last — depends on all restored capabilities being stable)
  DSL methods for sub-sequences, loops, counters, actions
  KiePackagesBuilder extensions
  PatternDSL integration tests
```

Each phase should be a separate commit with tests verifying both functionality and the zero-allocation constraint.

---

## Test Strategy

For each restored capability:
1. **Functional test** — does it work?
2. **Re-entrancy test** — does the epoch guard handle it?
3. **Sub-sequence interaction test** — does it work inside a sub-sequence?
4. **Performance assertion** — no unexpected allocations in the signal path

Restore original test classes (test files are in `drools-test-coverage/test-compiler-integration/src/test/java/org/drools/mvel/integrationtests/phreak/sequencing/`):
- `PhreakSequencerCounterTest` → updated for redesigned counter
- `PhreakSequencerSequenceLoopTest` → LoopController
- `PhreakSequencerSubsequenceTest` → SequenceStep
- `PhreakSequencerSubsequenceLoopTest` → Loop + sub-sequence
- `PhreakSequencerSubsequenceTimerTest` → Timer + sub-sequence
- `PhreakSequencerActionTest` → ActionStep
- `PhreakSequencerAggregatorTest` → AggregatorStep

Add new tests for interactions:
- Counter + revertable gate (XOR)
- VetoSignalProcessor + sub-sequence
- DelayFromMatchTimer + LoopController
- CompositeController (Timeout + Loop)
- Beta constraint + counter
- DSL integration for each restored step type
