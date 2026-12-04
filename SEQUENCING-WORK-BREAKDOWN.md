# Sequencing Restoration — Work Breakdown

Each chunk is the smallest independently verifiable, independently committable unit of work. After each chunk: the codebase compiles, all existing tests pass, and no review dimension is violated.

**Notation:**
- **Dims:** Which of the 17 review dimensions to verify (see `SEQUENCING-RESTORATION-PLAN.md`)
- **Parallel:** Chunks with the same dependencies that can be done simultaneously
- `SRC` = `drools-base/src/main/java/org/drools/base/reteoo`
- `SRC_SEQ` = `SRC/sequencing`
- `SRC_SP` = `SRC_SEQ/signalprocessors`
- `SRC_STEPS` = `SRC_SEQ/steps`
- `SRC_CORE` = `drools-core/src/main/java/org/drools/core/reteoo`
- `TEST` = `drools-test-coverage/test-compiler-integration/src/test/java/org/drools/mvel/integrationtests/phreak/sequencing`

---

## Phase 1: Foundational Performance

### 1.1a — Restore unrolled switch in LogicGateOutputSignalProcessor (consume path)

**Depends on:** nothing
**Files:** `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. Change constructor to accept `SignalIndex...` varargs
2. Add fields `gate1`/`index1` through `gate4`/`index4`, plus `int count` and `SignalIndex[] signalIndexes`
3. In constructor: extract first 4 entries into dedicated fields, store full array for fallback
4. Replace single-target `consume()` with fall-through switch: case 4→3→2→1→break, default→loop
5. All new fields must be `final`

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- All existing sequencing tests pass (they all use single-target — this must be backward compatible)
- Code review: no `new` in consume(), no iterator, no lambda (Dims 1, 6, 17)
- The `count` field is `final int` (Dim 3)

### 1.1b — Extend clearParentBit for multi-target (consume reversion path)

**Depends on:** 1.1a
**Files:** `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. Apply same unrolled switch pattern to `clearParentBit()` — case 4→3→2→1→break, default→loop calling `gate.clearInputBit(index, memory)` on each target

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- `VetoSignalProcessorTest` still passes (it exercises clearParentBit)
- Code review: same pattern as consume, no allocation (Dims 1, 6)

### 1.2 — Cache ContextEntry in DynamicFilter

**Depends on:** nothing (parallel with 1.1a)
**Files:** `SRC/DynamicFilter.java`
**Do:**
1. Add `private ContextEntry betaContextEntry` field (initially null)
2. In constructor or init: if constraint has declarations (is beta), call `betaConstraint.createContext()` once and store in field
3. In `test()` method: replace `betaConstraint.createContext()` call with reuse of `betaContextEntry`
4. Use `betaContextEntry.updateFromTuple(anchorTuple)` before evaluation

5. Add `private final boolean hasDeclarations` field, set in constructor from `constraint.getRequiredDeclarations().length > 0`
6. Replace `constraint.getRequiredDeclarations().length == 0` check in `assertObject()` with `!hasDeclarations`

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- Existing tests pass (most are alpha-only; check `PhreakSequencerLogicGateTest`)
- Code review: `test()` method has ZERO `new` calls (Dim 1)
- `betaContextEntry` field exists and is set once (Dim 8)
- `hasDeclarations` field is `final boolean` — no `getRequiredDeclarations()` call in `assertObject()` (Dims 1, 3)

### 1.3 — Restore NOR and NAND gates

**Depends on:** nothing (parallel with 1.1a, 1.2)
**Files:** `SRC_SP/Gates.java`, `TEST/GatesTest.java`
**Do:**
1. Add `public static boolean nor(long a, long b) { return (a | b) == 0L; }`
2. Add `public static boolean nand(long a, long b) { return (a & b) == 0L; }`
3. Add test methods in `GatesTest.java` covering: nor(0,0)→true, nor(1,0)→false, nor(0,1)→false, nor(1,1)→false; nand(0,0)→true, nand(1,0)→true, nand(0,1)→true, nand(1,1)→false
4. Test with negative longs (bit 63 set) to match the or() bug fix pattern

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- `GatesTest` passes, including new nor/nand test methods
- Code review: static methods, no allocation, no side effects (Dims 1, 7)

### 1.4a — Cache sequencer reference in SequenceMemory

**Depends on:** nothing (parallel with 1.1a, 1.2, 1.3)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class)
**Do:**
1. Add `private Sequencer sequencer` field to SequenceMemory
2. Set it during SequenceMemory creation (passed from SequencerMemoryImpl)
3. Add `public Sequencer getSequencer()` accessor
4. Update callers that currently do `memory.getSequencerMemory().getSequencer()` to use `memory.getSequencer()` where the memory is a SequenceMemory

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- All existing tests pass
- Code review: eliminated one getter chain level on the path to sequencer (Dim 4)

---

## Phase 6a: JIT + Layout (independent of capability restoration)

### 6.11a — Final fields audit: LogicGate

**Depends on:** 1.1a (because LogicGateOutputSignalProcessor fields changed)
**Files:** `SRC_SP/LogicGate.java`
**Do:**
1. Mark ALL construction-time fields `final`: `gateIndex`, `allMatched`, `predicate`, `output`, `timer`, `filterIndexes`, `signalAdapterIndexes`, `statusCanRevert`, `reversionOutput`, `totalInputs`
2. If any field is currently set outside the constructor, refactor to set in constructor

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- All tests pass
- Code review: every non-static field on LogicGate has `final` modifier (Dim 3, 17)

### 6.11b — Final fields audit: SignalAdapter, DynamicFilter, SignalProcessor subclasses

**Depends on:** 1.2 (because DynamicFilter has new betaContextEntry field)
**Files:** `SRC/SignalAdapter.java`, `SRC/DynamicFilter.java`, `SRC_SP/TerminatingSignalProcessor.java`, `SRC_SP/VetoSignalProcessor.java`, `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. Mark ALL construction-time fields `final` on each class
2. For SignalAdapter: `output`, `signalBitIndex`, `filterIndex`, `registrationEpoch`
3. For DynamicFilter: `constraint`, `betaContextEntry` (from 1.2)
4. For TerminatingSignalProcessor/VetoSignalProcessor: verify singleton pattern fields are `static final`

**Verify:**
- Compiles
- All tests pass
- Grep: `grep -n "private [^f]" <each file>` returns nothing for non-static instance fields (Dim 3, 17)

### 6.2 — Hot-field ordering on LogicGate

**Depends on:** 6.11a
**Files:** `SRC_SP/LogicGate.java`
**Do:**
1. Reorder field declarations: HOT first (`gateIndex`, `allMatched`, `predicate`, `output`), then WARM (`filterIndexes`, `signalAdapterIndexes`, `totalInputs`), then COLD (`timer`, `statusCanRevert`, `reversionOutput`)
2. Add a one-line comment: `// fields ordered hot → cold for cache line packing`

**Verify:**
- Compiles
- All tests pass
- Code review: field order matches hot→warm→cold grouping (Dim 2)

### 6.5 — Pre-compute signalBitMask

**Depends on:** 6.11b (SignalAdapter fields must be final)
**Files:** `SRC/SignalAdapter.java`, `SRC_SP/SignalProcessor.java`, `SRC_SP/LogicGate.java`, `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. Add `private final long signalBitMask` field to SignalAdapter, computed as `1L << (signalBitIndex - 1)` in constructor
2. Change `SignalProcessor.consume(int signalBitIndex, SequenceMemory, ValueResolver)` signature to `consume(long signalBitMask, SequenceMemory, ValueResolver)`
3. Update `SignalAdapter.receive()` to pass `signalBitMask` instead of `signalBitIndex`
4. Update `LogicGate.consume(long signalBitMask, ...)` to use the mask directly: `gateMemory[gateIndex] | signalBitMask`
5. Update `LogicGateOutputSignalProcessor.consume()` unrolled switch to pass masks
6. Update all test code that calls consume with int to pass the mask

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- ALL sequencing tests pass
- Code review: `LogicGate.consume()` has zero shift operations (`<<`), only OR with pre-computed mask (Dims 1, 5)
- `signalBitMask` is `final` (Dim 3)

### 6.6 — Package-private register arrays in SequenceMemory

**Depends on:** nothing (parallel with 6.5)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class), `SRC_SP/LogicGate.java`
**Do:**
1. Change `private long[] gateMemory` to package-private `long[] gateMemory` in SequenceMemory
2. Change `private boolean[] gateMatched` to package-private `boolean[] gateMatched`
3. In `LogicGate.consume()`: replace `memory.getLogicGateMemory()` with `memory.gateMemory`
4. In `LogicGate.consume()`: replace `memory.isLogicGateMatched(gateIndex)` with `memory.gateMatched[gateIndex]`
5. Keep the getter methods for callers outside the package

**Verify:**
- Compiles
- All tests pass
- Code review: `LogicGate.consume()` has zero method calls for array access — direct field access only (Dim 4)

### 6.8 — Common-case-first branching in LogicGate

**Depends on:** 6.5 and 6.6 (consume method signature changed)
**Files:** `SRC_SP/LogicGate.java`
**Do:**
1. Restructure `consume()` so the common case (no match) returns early:
   ```java
   if (!predicate.test(currentMatched, allMatched)) return;
   // rare: gate matched
   if (memory.gateMatched[gateIndex]) return;
   memory.gateMatched[gateIndex] = true;
   output.consume(memory, vr);
   ```
2. Ensure reversion path (`statusCanRevert`) is AFTER the common-case return

**Verify:**
- Compiles
- All tests pass, including VetoSignalProcessorTest (reversion still works)
- Code review: first statement after bitmask OR is an early return for the no-match case (Dim 5)

### 6.1a — Bitmask adapter dispatch: data structure change in DynamicFilter

**Depends on:** 6.11b (DynamicFilter fields final)
**Files:** `SRC/DynamicFilter.java`, `SRC/SignalAdapter.java`
**Do:**
1. Remove `extends AbstractLinkedListNode<DynamicFilter>` from DynamicFilter (and linked-list fields)
2. Replace `LinkedList<SignalAdapter>` with `SignalAdapter[] adapters` (fixed array sized at construction) and `long activeAdapters` bitmask
3. Add `activateAdapter(int index)` and `deactivateAdapter(int index)` using bitmask OR/AND
4. Remove `extends AbstractLinkedListNode<SignalAdapter>` from SignalAdapter (remove prev/next fields)
5. Update `assertObject()` to use bitmask iteration: `Long.numberOfTrailingZeros` + `active &= active - 1`
6. Preserve the epoch guard inside the bitmask iteration loop

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- NOTE: drools-core will NOT compile yet (SequenceNode references linked-list API). This is OK — the next chunk fixes that.
- Code review: `assertObject()` has zero `getNext()` calls, zero pointer chasing (Dim 2)
- `activeAdapters` is a `long` (not Long), `adapters` is `SignalAdapter[]` (Dims 1, 7)

### 6.1b — Bitmask adapter dispatch: update SequenceNode and SequencerMemoryImpl

**Depends on:** 6.1a
**Files:** `SRC_CORE/SequenceNode.java`, `SRC_CORE/sequencing/SequencerMemoryImpl.java`
**Do:**
1. Update `SequenceNode.AlphaAdapter` to no longer use linked-list iteration for DynamicFilters
2. Update `SequenceNodeMemory` to store `DynamicFilter[]` flat array instead of `LinkedList<DynamicFilter>[]`
3. Update adapter activation/deactivation calls in SequencerMemoryImpl to use the new bitmask API
4. Update `SequenceMemory.activateSignalAdapter()` / `deactivateSignalAdapter()` to call `filter.activateAdapter(index)` / `filter.deactivateAdapter(index)`

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- ALL existing sequencing tests pass
- Code review: no `LinkedList` imports remain in sequencing files (Dim 2)

### 6.12 — Autoboxing audit

**Depends on:** 6.5 (signalBitMask is long, not int)
**Files:** all files under `SRC_SEQ/`, `SRC_SP/`, `SRC/DynamicFilter.java`, `SRC/SignalAdapter.java`
**Do:**
1. Grep for `Predicate<Long>`, `Function<Long`, `Consumer<Long>`, `BiPredicate<Long` — there should be NONE
2. Verify `LongBiPredicate` and `LongPredicate` are used instead
3. Verify no `Long.valueOf()` or implicit boxing on the signal path
4. Verify `CircularArrayList` generic parameter is `Object` (not `Long` or other wrapper)

**Verify:**
- `grep -rn "Predicate<Long\|Function<Long\|Consumer<Long\|BiPredicate<Long" SRC_SEQ/ SRC_SP/` returns nothing
- Code review: all functional interfaces on the signal path use primitive specialisations (Dim 7)

---

## Phase 2: Signal Processing Capability Restoration

### 2.1a — Add counter memory arrays to SequenceMemory

**Depends on:** Phase 1 complete, 6.6 (package-private fields)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class)
**Do:**
1. Add `long[] counterMemories` field — nullable, lazily allocated
2. Add `boolean[] counterMatched` field — nullable, lazily allocated
3. Add accessors: `getCounterMemories()`, `isCounterMatched(int)`, `setCounterMatched(int, boolean)`
4. Add sizing parameter to SequenceMemory constructor for counter count (0 = no counters, arrays stay null)
5. Add `resetCounterMemory(int counterIndex)` — sets counterMemories[i]=0, counterMatched[i]=false

**Verify:**
- Compiles
- All tests pass (no test uses counters yet — this is additive)
- Code review: arrays are null when counterCount is 0 — lazy allocation (Dim 4 from Performance Principles)

### 2.1b — Implement ConditionalSignalCounter

**Depends on:** 2.1a
**Files:** `SRC_SP/ConditionalSignalCounter.java` (new file)
**Do:**
1. Create class extending `SignalProcessor`
2. Fields: `final int counterIndex`, `final LongPredicate constraint`, `final SignalProcessor output`, `final int outputBitIndex`
3. Static final predicates: `ONE = c -> c == 1`, `NONE = c -> c == 0`, `ANY = c -> true`
4. Implement `consume(long signalBitMask, SequenceMemory memory, ValueResolver vr)`:
   - Increment `memory.getCounterMemories()[counterIndex]`
   - Test `constraint.test(newCount)`
   - If matched && !wasMatched → `output.consume(outputBitIndex_as_mask, memory, vr)` (direct call)
   - If !matched && wasMatched → `memory.getSequence().fail(memory, vr)` (direct call)
   - NO lambda, NO Consumer wrapper
5. Implement `reset(SequenceMemory memory, ValueResolver vr)` — calls `memory.resetCounterMemory(counterIndex)`

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- Code review: `consume()` has ZERO `new`, ZERO lambda expressions, ZERO `Consumer<>` (Dim 1)
- All fields are `final` (Dim 17)
- Grep: `grep -n "new \|Consumer\|Supplier\|Function" ConditionalSignalCounter.java` returns nothing

### 2.1c — Wire ConditionalSignalCounter into gate activation and add test

**Depends on:** 2.1b
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory.activateSignalAdapter), `SRC_CORE/sequencing/SequencerMemoryImpl.java`, `TEST/PhreakSequencerCounterTest.java` (new file)
**Do:**
1. In `SequenceMemory.activateSignalAdapter()`: if a counter is configured for this signal, wire `ConditionalSignalCounter` between the SignalAdapter and the LogicGate (counter wraps the gate as its output)
2. Update `SequencerMemoryImpl.getOrCreateSequenceMemory()` to size counter arrays based on counter configuration
3. Create `PhreakSequencerCounterTest.java` with tests:
   - `testCounterAtLeast3`: signal fires 3 times, gate matches on 3rd signal only
   - `testCounterExactly1`: signal fires twice, gate matches on 1st, fails on 2nd
   - `testCounterWithMultipleGates`: two gates, one with counter, one without

**Verify:**
- Compiles
- All existing tests pass
- New `PhreakSequencerCounterTest` passes
- Code review: activateSignalAdapter has no lambda allocation (Dim 1)

### 2.1d — Counter reset on step deactivation

**Depends on:** 2.1a
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class)
**Do:**
1. Extend `resetLogicGateMemory(int gateIndex)` to also reset the counter memory and counter matched state for any counter associated with that gate
2. Add `resetCounterMemory(int counterIndex)` — sets `counterMemories[counterIndex] = 0` and clears the counter's bit in `counterMatchedMask`
3. Ensure `deactivateSignalAdapter()` calls the counter reset when a counter-wrapped adapter is deactivated

**Verify:**
- Compiles
- All existing tests pass
- Add a test method in `PhreakSequencerCounterTest` (created in 2.1c): sequence with counter inside a loop (LoopController). Verify counter resets to zero on each loop iteration, not cumulative across iterations. E.g., counter `atLeast(3)` fires on signal 3 of each iteration, not on signal 3 total.
- Code review: reset is a primitive write (`= 0`, bitmask `&= ~bit`), no allocation (Dim 1)

### 2.3a — Pack boolean[] gateMatched into long matchedMask

**Depends on:** 2.1a (SequenceMemory counter fields established), 6.6 (package-private fields)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class), `SRC_SP/LogicGate.java`
**Do:**
1. Replace `boolean[] gateMatched` field with `long matchedMask` (single long, 1 bit per gate)
2. Replace `isLogicGateMatched(int i)`: `return (matchedMask & (1L << i)) != 0;`
3. Replace `setLogicGateMatched(int i, true)`: `matchedMask |= (1L << i);`
4. Replace `setLogicGateMatched(int i, false)`: `matchedMask &= ~(1L << i);`
5. Replace `resetLogicGateMemory(int gateIndex)` matched-state reset: clear the bit in `matchedMask` instead of `gateMatched[gateIndex] = false`
6. If package-private (6.6): update `LogicGate.consume()` to use `memory.matchedMask` directly
7. Update all callers of `isLogicGateMatched()` / `setLogicGateMatched()`

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- ALL existing sequencing tests pass
- Code review: no `boolean[]` for gate matched state anywhere in SequenceMemory (Dim 7)
- `matchedMask` is a primitive `long`, not `Long` (Dim 7)
- Reset is `matchedMask = 0L` or single bit clear — no `Arrays.fill` (Dim 7)

### 2.3b — Pack counter matched state into long counterMatchedMask

**Depends on:** 2.3a, 2.1b (ConditionalSignalCounter exists)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class), `SRC_SP/ConditionalSignalCounter.java`
**Do:**
1. Replace `boolean[] counterMatched` (from 2.1a) with `long counterMatchedMask`
2. Replace `isCounterMatched(int i)`: `return (counterMatchedMask & (1L << i)) != 0;`
3. Replace `setCounterMatched(int i, true)`: `counterMatchedMask |= (1L << i);`
4. Replace `setCounterMatched(int i, false)`: `counterMatchedMask &= ~(1L << i);`
5. Update `ConditionalSignalCounter.consume()` to use the bitmask accessors
6. Update `resetCounterMemory()` to clear the bit in `counterMatchedMask`

**Verify:**
- Compiles
- ALL sequencing tests pass, including counter tests from 2.1c
- Code review: no `boolean[]` for counter matched state (Dim 7)
- Consistent with 2.3a — both gate and counter matched states are bitmasks

### 2.2a — Restore DelayFromActivatedTimer

**Depends on:** Phase 1 complete
**Files:** `SRC_SP/LogicGate.java` (inner class)
**Do:**
1. Add `static class DelayFromActivatedTimer implements PropagationTimer`
2. `activated()`: schedules timer via `LogicGateJob`, stores JobHandle
3. `matched()`: no-op (match is suppressed until timer fires)
4. `deactivated()`: cancels timer via `memory.cancelJobHandle()`
5. Use `ValueResolver.TimerAction` pattern (not `AbstractPropagationEntry`)
6. Timer action: check if gate matched → propagate match; else → propagate fail. Include monotonicity guard.

**Verify:**
- Compiles
- All existing tests pass (no existing test uses this timer)
- Code review: no `System.out.println` (Dim 1), implements `ValueResolver.TimerAction` not `AbstractPropagationEntry`

### 2.2b — Restore DelayFromMatchTimer

**Depends on:** 2.2a (shares timer action infrastructure)
**Files:** `SRC_SP/LogicGate.java` (inner class)
**Do:**
1. Add `static class DelayFromMatchTimer implements PropagationTimer`
2. `activated()`: no-op
3. `matched()`: schedules delay timer — propagation happens when timer fires
4. `deactivated()`: cancels timer
5. Same `ValueResolver.TimerAction` pattern

**Verify:**
- Compiles
- All tests pass
- Code review: same quality checks as 2.2a

### 2.2c — Add delay timer tests

**Depends on:** 2.2a, 2.2b
**Files:** `TEST/PhreakSequencerDelayTimerTest.java` (new)
**Do:**
1. Test DelayFromActivatedTimer: schedule timer, signal matches before timer → match propagated when timer fires
2. Test DelayFromActivatedTimer: timer fires before match → fail
3. Test DelayFromMatchTimer: signal matches → delay → timer fires → match propagated
4. Test DelayFromMatchTimer: signal matches → step deactivated before timer → no propagation

**Verify:**
- All new tests pass
- All existing timer tests still pass (`PhreakSequencerTimeoutTest`)

---

## Phase 3: State Machine Capability Restoration

### 3.8 — Restore Step interface with onFail and StepFactory

**Depends on:** Phase 2 complete
**Files:** `SRC_STEPS/Step.java`, `SRC_STEPS/AbstractStep.java`
**Do:**
1. Add `void onFail(SequenceMemory memory, ValueResolver vr)` to Step interface
2. Add `StepFactoryType` enum: `LOGIC_CIRCUIT`, `SEQUENCE`, `AGGREGATOR`, `ACTION`
3. Expand `StepFactory` with fields for each type's configuration and a switch-based `createStep()`
4. In `AbstractStep`: add `StepFailureHandler failureHandler` field (default: `FailStackFailureHandler.getInstance()`)
5. Create `FailStackFailureHandler` as a singleton — deactivates step and calls `sequence.fail()`
6. `LogicCircuitStep.onFail()`: delegates to failureHandler

**Verify:**
- Compiles
- All existing tests pass (LogicCircuitStep now has onFail but it's never called in existing tests)
- Code review: `FailStackFailureHandler` is a singleton, no allocation (Dim 1)

### 3.5 — Restore onStart/onEnd callbacks

**Depends on:** 3.8 (Step interface expanded)
**Files:** `SRC_SEQ/Sequence.java`
**Do:**
1. Add `private Consumer<SequenceMemory> onStart` field (nullable)
2. Add `private Consumer<SequenceMemory> onEnd` field (nullable)
3. Add setters: `setOnStart()`, `setOnEnd()`
4. In `DefaultController.start()`: if `sequence.onStart != null`, call it
5. In `DefaultController.end()`: if `sequence.onEnd != null`, call it

**Verify:**
- Compiles
- All existing tests pass
- Code review: null-check before call — no overhead when unused. Consumer is a field, not per-event (Dims 1, 4)

### 3.3a — Add count field to SequenceMemory

**Depends on:** 3.5
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class)
**Do:**
1. Add `private int count` field with `getCount()` / `setCount(int)` accessors
2. Reset count to 0 in `clearData()`

**Verify:**
- Compiles
- All tests pass
- Code review: `int count` is a primitive, not Integer (Dim 7)

### 3.3b — Implement LoopController

**Depends on:** 3.3a, 3.5
**Files:** `SRC_SEQ/Sequence.java` (new inner class)
**Do:**
1. Add `static class LoopController implements SequenceController`
2. Field: `final Predicate<SequenceMemory> predicate`
3. `start()`: set step=0, activate step[0]
4. `next()`: delegate to `DefaultController.getInstance().next()`
5. `end()`: increment count, test predicate → restart or pop+match
6. `restart()`: deactivate current step, clearData(), start()

**Verify:**
- Compiles
- All existing tests pass

### 3.3c — Add LoopController test

**Depends on:** 3.3b
**Files:** `TEST/PhreakSequencerSequenceLoopTest.java` (new)
**Do:**
1. Test: 2-step sequence with LoopController, predicate `count < 3`. Verify sequence completes 3 times then terminates.
2. Test: Loop with predicate that always returns true (verify at least 10 iterations work)
3. Test: Loop with predicate that returns false immediately (verify sequence completes once)

**Verify:**
- New test passes
- All existing tests pass

### 3.4 — Implement CompositeController (structural/modifier separation)

**Depends on:** 3.3b (LoopController exists to compose with)
**Files:** `SRC_SEQ/Sequence.java` (new inner class)
**Do:**
1. Add `static class CompositeController implements SequenceController`
2. Fields: `final SequenceController primary` (structural — DefaultController or LoopController) + `final SequenceController[] modifiers` (behavioural — TimeoutController, etc.)
3. `start()`: primary first, then modifiers (primary sets up step state, modifiers schedule timers on that state)
4. `next()`: primary ONLY — modifiers must NOT advance steps (this prevents double-advance)
5. `end()`: modifiers first (cleanup timers), then primary last (may pop stack or fire match)
6. `restart()`: modifiers first (cancel timers), then primary (reset step state)
7. Test: CompositeController(LoopController, TimeoutController) — loop 3 times with 5s timeout

**Verify:**
- Compiles
- New test: `PhreakSequencerCompositeControllerTest.java` — loop+timeout combo
- Code review: `next()` calls `primary.next()` ONLY, NO modifier loop (Dim 15 — execution path clarity)
- Code review: `end()` runs modifiers BEFORE primary (Dim 13 — correctness)
- Code review: modifier iteration uses `for (int i = 0; ...)`, not for-each or stream (Dim 6)
- All existing tests pass

### 3.1a — Restore sub-sequence stack in SequencerMemory interface

**Depends on:** 3.3b (LoopController needs pop for sub-sequences)
**Files:** `SRC_SEQ/SequencerMemory.java`
**Do:**
1. Add `void pushSequence(SequenceMemory sm)`
2. Add `SequenceMemory popSequence()`
3. Add `SequenceMemory getCurrentSequence()`
4. Add `int getStackDepth()`
5. Keep existing PR methods (`getOrCreateSequenceMemory`, `getData`, `match`)

**Verify:**
- Compiles: `mvn compile -pl drools-base` (interface only — implementation in next chunk)

### 3.1b — Implement sub-sequence stack in SequencerMemoryImpl

**Depends on:** 3.1a
**Files:** `SRC_CORE/sequencing/SequencerMemoryImpl.java`
**Do:**
1. Add `ArrayList<SequenceMemory> sequenceStack = new ArrayList<>(4)` field
2. Implement `pushSequence()`: `sequenceStack.add(sm)`
3. Implement `popSequence()`: `sequenceStack.remove(sequenceStack.size() - 1)`
4. Implement `getCurrentSequence()`: `sequenceStack.get(sequenceStack.size() - 1)`
5. Implement `getStackDepth()`: `sequenceStack.size()`
6. Keep existing `childSequenceMemory` for backward compatibility with current single-child usage

**Verify:**
- Compiles
- All existing tests pass
- Code review: ArrayList pre-sized to 4 (Dim 1 — avoids resize for typical depth)

### 3.2 — Implement SequenceStep

**Depends on:** 3.1b, 3.8 (Step interface with onFail)
**Files:** `SRC_STEPS/SequenceStep.java` (new file)
**Do:**
1. Create class extending AbstractStep
2. Field: `final Sequence childSequence`
3. `activate()`: get SequencerMemory, create child data via `getOrCreateSequenceMemory`, push onto stack, call `childSequence.start()`
4. `deactivate()`: pop from stack
5. `onFail()`: delegate to failureHandler

**Verify:**
- Compiles
- Code review: `childSequence` is `final` (Dim 17), `activate` creates CircularArrayList for child data (Dim 11 — per-filter-slot model preserved)

### 3.2b — SequenceStep test

**Depends on:** 3.2
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (new), `SRC_SEQ/Sequencer.java` (restore populateSequences)
**Do:**
1. Restore `populateSequences()` recursive walk in Sequencer (Plan §4.4)
2. Test: parent sequence with 3 steps, step 2 is a SequenceStep with 2 sub-steps. Verify full traversal: parent-step-0 → parent-step-1 → sub-step-0 → sub-step-1 → parent-step-2
3. Test: nested sub-sequences (2 levels deep)
4. Test: sub-sequence with veto — VetoSignalProcessor restarts only the sub-sequence

**Verify:**
- New tests pass
- All existing tests pass
- Code review: populateSequences is build-time only, not per-event (Dim 1)

### 3.6 — Implement ActionStep

**Depends on:** 3.8 (Step interface)
**Files:** `SRC_STEPS/ActionStep.java` (new), `TEST/PhreakSequencerActionTest.java` (new)
**Do:**
1. Create class extending AbstractStep
2. Field: `final Consumer<SequenceMemory> action`
3. `activate()`: call `action.accept(memory)`, then `memory.getSequence().next(memory, vr)`
4. `deactivate()`: no-op
5. Test: 3-step sequence, step 2 is ActionStep that sets a flag on memory. Verify flag is set and step auto-advances.

**Verify:**
- Compiles
- New test passes
- Code review: Consumer is a final field set at construction, not allocated per-event (Dim 1)

### 3.7 — Implement AggregatorStep

**Depends on:** 3.2 (SequenceStep), 3.5 (onEnd callbacks)
**Files:** `SRC_STEPS/AggregatorStep.java` (new), `TEST/PhreakSequencerAggregatorTest.java` (new)
**Do:**
1. Create class extending SequenceStep
2. Constructor wires `childSequence.setOnEnd(consumer)`
3. Test: aggregator step that counts events across sub-sequence completion

**Verify:**
- Compiles
- New test passes
- Code review: onEnd consumer set at construction, not per-event (Dim 1)

### 3.9 — Update StepFactory for all 4 step types

**Depends on:** 3.6, 3.7, 3.2 (all step types exist)
**Files:** `SRC_STEPS/Step.java` (StepFactory)
**Do:**
1. Update StepFactory to handle all 4 types in switch: LOGIC_CIRCUIT, SEQUENCE, AGGREGATOR, ACTION
2. Each case creates the appropriate Step subtype

**Verify:**
- Compiles
- All tests pass
- Code review: switch-based factory, no reflection (Dim 6)

---

## Phase 4: Architectural Alignment

All chunks in this phase can be done **IN PARALLEL** (no inter-dependencies).

### 4.1 — Verify VetoSignalProcessor + sub-sequences

**Depends on:** 3.2b (sub-sequences working)
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (add test method)
**Do:**
1. Add test: sub-sequence with a not-step (VetoSignalProcessor). When vetoed event arrives, only the sub-sequence restarts — parent continues from its current step.
2. Verify `memory.getSequence()` returns the sub-sequence, not the root.

**Verify:**
- New test passes
- All existing tests pass

### 4.2 — Verify gate reversion + counters

**Depends on:** 2.1c (counters working), and XOR gates working
**Files:** `TEST/PhreakSequencerCounterTest.java` (add test method)
**Do:**
1. Add test: XOR gate with counter upstream. Counter counts to 3, gate matches. Then another input arrives — gate reverts (XOR unmatch). Verify counter is NOT decremented (monotonic).
2. Document decision in test comment.

**Verify:**
- New test passes
- All existing tests pass

### 4.3 — Verify epoch guard + sub-sequence push

**Depends on:** 3.2b (sub-sequences working)
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (add test method)
**Do:**
1. Add test: sub-sequence push during assertObject. The first step's gate match pushes a sub-sequence whose first step registers adapters on the SAME DynamicFilter. Verify the triggering event does NOT fire into the new adapters.
2. This tests the epoch guard's effectiveness across stack transitions.

**Verify:**
- New test passes

### 4.4 — Restore Sequencer.populateSequences

**Depends on:** 3.2 (SequenceStep exists)
**Note:** This is covered in 3.2b above. No separate chunk needed.

### 4.5 — Document per-filter data isolation across sub-sequence boundaries

**Depends on:** 3.2b
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (add test method)
**Do:**
1. Add test: parent sequence stores data in filter slot 0. Sub-sequence stores data in its own filter slot 0. Verify they don't interfere (each SequenceMemory has its own data).

**Verify:**
- New test passes

### 4.7 — Move clearParentBit to SignalProcessor base class

**Depends on:** 1.1b (clearParentBit exists on LogicGateOutputSignalProcessor)
**Files:** `SRC_SP/SignalProcessor.java`, `SRC_SP/LogicGateOutputSignalProcessor.java`, `SRC_SP/LogicGate.java`
**Do:**
1. Add `public void clearParentBit(SequenceMemory memory, ValueResolver vr) { }` default no-op method to `SignalProcessor`
2. Override in `LogicGateOutputSignalProcessor` with the existing implementation
3. In `LogicGate`: remove all `instanceof LogicGateOutputSignalProcessor` checks. Replace with polymorphic `output.clearParentBit(memory, vr)` call.
4. Same for `reversionOutput.clearParentBit(memory, vr)` if applicable

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- ALL existing sequencing tests pass, especially `VetoSignalProcessorTest`
- `grep -rn "instanceof.*LogicGateOutputSignalProcessor" SRC_SP/LogicGate.java` returns nothing (Dim 6)
- Code review: no type-unsafe dispatch in LogicGate (Dim 6, 15)

---

## Phase 6b: Advanced Performance

### 6.13a — DynamicFilter linked list → bitmask (Tier 1)

**Depends on:** 6.1b (SignalAdapter bitmask done)
**Files:** `SRC_CORE/SequenceNode.java` (AlphaAdapter, SequenceNodeMemory)
**Do:**
1. Replace `LinkedList<DynamicFilter>[]` in SequenceNodeMemory with `long[] activeFilterMask` + `int[][] adapterFilterIndexes`
2. Update AlphaAdapter.assertObject to iterate via bitmask: `Long.numberOfTrailingZeros` + `active &= active - 1`
3. Update filter activation/deactivation to set/clear bitmask bits

**Verify:**
- Compiles
- All tests pass
- Code review: no LinkedList import in SequenceNode (Dim 2)
- AlphaAdapter.assertObject has zero `getNext()` calls

### 6.15a — DynamicFilter beta path split

**Depends on:** 1.2 (beta constraint caching done)
**Files:** `SRC/DynamicFilter.java`
**Do:**
1. Extract the beta constraint iteration path (the `else` branch with `test()` calls per adapter) into a separate `private void assertObjectBeta(InternalFactHandle handle, int startEpoch, ValueResolver vr)` method
2. The alpha path remains inline in `assertObject()`
3. `assertObject()` calls `assertObjectBeta()` only when `hasDeclarations` is true

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- All existing tests pass
- Code review: `assertObject()` method body is shorter — only contains the alpha path inline. Beta path is in a separate method (Dim 9)
- The JIT is less likely to inline `assertObjectBeta()` into the alpha hot path, keeping alpha I-cache footprint small

### 6.14a — GC zero-allocation validation test

**Depends on:** All Phase 1-3 complete
**Files:** `TEST/ZeroAllocationTest.java` (new)
**Do:**
1. Set up a 2-step AND-gate sequence
2. Warm up JIT: 10,000 signal cycles
3. Force GC
4. Record `ThreadMXBean.getThreadAllocatedBytes()`
5. Process 100,000 signals
6. Record allocated bytes after
7. Assert delta < 1024 bytes (epsilon for JIT artifacts)

**Verify:**
- Test passes
- If it fails: identifies which allocation was introduced — fix before proceeding

### 6.10 — Inlining depth verification

**Depends on:** 3.4 (CompositeController exists)
**Files:** documentation only (comment in `Sequence.java`)
**Do:**
1. Count the actual inlining depth of the signal path with CompositeController
2. If > 9 levels, consider unrolling the first controller call in CompositeController
3. Document the depth count as a comment in Sequence.java

**Verify:**
- Depth count documented
- If unrolling was needed: test that it still passes

### 6.9 — Document monomorphic call sites

**Depends on:** all signal processor types exist
**Files:** `SRC_SP/SignalProcessor.java` (comment)
**Do:**
1. Add a comment listing the call site analysis table from the plan
2. Mark which sites are mono/bi/megamorphic

**Verify:**
- Comment exists, is accurate

---

## Phase 7: API + UX

### 7.1 — LogicGate builder

**Depends on:** 6.11a (LogicGate fields final)
**Files:** `SRC_SP/LogicGate.java` (add inner Builder class)
**Do:**
1. Add `static class Builder` with fluent methods: `inputs()`, `function()`, `output()`, `filterBinding()`, `timer()`, `revertable()`
2. `build()` validates: inputCount matches bindings, gateIndex ≥ 0
3. `build()` computes `allMatched` automatically
4. `build()` returns `LogicGate` with all final fields

**Verify:**
- Compiles
- Add `LogicGateBuilderTest.java`: build a gate via builder, verify it matches a manually constructed one
- Builder validation: test that missing inputs throws IllegalArgumentException with message

### 7.2 — LogicCircuit builder

**Depends on:** 7.1
**Files:** `SRC_SP/LogicCircuit.java` (add builder)
**Do:**
1. Tree-structured builder: `.gate(Gates::and).input(filter(0)).input(gate(Gates::or).input(filter(1)).input(filter(2))).build()`
2. Auto-assigns gate indices, computes bit positions, creates LogicGateOutputSignalProcessors
3. Returns `LogicGate[]` for runtime use

**Verify:**
- Compiles
- Add `LogicCircuitBuilderTest.java`: build composite circuit, verify gate count, wiring, and that signal processing works identically to manually wired version

### 7.3 — Sequence builder

**Depends on:** 7.2, 3.9 (all step types)
**Files:** `SRC_SEQ/Sequence.java` (add builder)
**Do:**
1. Fluent builder: `.step()`, `.action()`, `.onStart()`, `.onEnd()`, `.loop()`, `.within()`, `.build()`
2. Auto-creates appropriate Step subtypes
3. Auto-composes controllers: loop+within → CompositeController

**Verify:**
- Compiles
- Add `SequenceBuilderTest.java`: build sequence via builder, verify step types and controller composition

### 7.4 — State machine lifecycle diagram

**Depends on:** nothing
**Files:** `SRC_SEQ/Sequence.java`
**Do:**
1. Add the ASCII state diagram from the plan as a comment at the top of Sequence.java
2. Document IDLE/ACTIVE/COMPLETED state encoding

**Verify:**
- Comment exists and matches the plan's diagram

### 7.5 — Naming consistency pass

**Depends on:** nothing
**Files:** `SRC_SP/TerminatingSignalProcessor.java`, `SRC_SEQ/Sequence.java`
**Do:**
1. Rename `MATCH` back to `INSTANCE` on TerminatingSignalProcessor
2. Rename `isLogicGateMatched()` boolean accessor method (keep field name `gateMatched`)
3. Update all references

**Verify:**
- Compiles
- All tests pass
- `grep -rn "\.MATCH" SRC_SP/` returns nothing (only INSTANCE)

### 7.6-7.7 — Step and filter labels

**Depends on:** 7.3 (builder exists)
**Files:** `SRC_SEQ/Sequence.java`, `SRC/DynamicFilterProto.java`
**Do:**
1. Add optional `String[] stepLabels` on Sequence (set by builder, null if no labels)
2. Add optional `String label` on DynamicFilterProto
3. Used in `toString()` only — never read on signal path

**Verify:**
- Compiles
- All tests pass
- Code review: label fields are never accessed in assertObject/consume/receive (Dim 1)

### 7.8 — Builder error messages

**Depends on:** 7.1, 7.2, 7.3
**Files:** all builder classes
**Do:**
1. Each builder's `build()` throws `IllegalArgumentException` with contextual messages
2. Test: each error condition produces a message containing the sequence/gate name and the specific problem

**Verify:**
- Tests for each builder validation error

### 7.10a — Topology validation: cycle detection

**Depends on:** 7.1, 7.2 (builders exist)
**Files:** Builder classes from 7.1 (LogicGate.Builder) and 7.2 (LogicCircuit builder)
**Do:**
1. In `LogicCircuit.builder().build()`: walk the gate graph (DFS or BFS from root). If a gate's output chain reaches itself, throw `IllegalArgumentException("Cycle detected in gate graph: gate[N] → ... → gate[N]")`
2. In `Sequence.builder().build()`: walk the sub-sequence tree. If a Sequence S contains a SequenceStep that pushes S (directly or transitively), throw `IllegalArgumentException("Recursive sub-sequence: S → ... → S")`
3. Add test: intentionally create a cyclic gate graph, verify exception with message
4. Add test: intentionally create a recursive sub-sequence, verify exception with message

**Verify:**
- Compiles
- Tests for cyclic and recursive topologies throw with contextual messages
- Tests for valid topologies pass without exception
- Code review: validation runs at build time only, no runtime cost (Dim 10)

### 7.10b — Topology validation: bounds and reachability

**Depends on:** 7.10a
**Files:** Builder classes
**Do:**
1. In `LogicGate.Builder.build()`: verify `filterIndex < totalFilters` for each filterBinding. Throw `IllegalArgumentException("LogicGate[N]: filterIndex M exceeds total filters (K)")` on violation
2. In `Sequence.builder().build()`: check each step N (N > 0) — does at least one gate in step N-1 terminate to it? If not, warn (log, don't throw — some steps may be activated programmatically via ActionStep)
3. Verify existing `totalInputs > Long.SIZE` check is present in builder (not just constructor)
4. Add tests for each validation

**Verify:**
- Compiles
- Tests for out-of-bounds filterIndex throw with message
- Tests for unreachable steps produce a warning (log check)
- All existing tests pass

### 7.11 — Thread-safety documentation

**Depends on:** nothing (parallel with any Phase 7 work)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory), `SRC_CORE/sequencing/SequencerMemoryImpl.java`, `SRC/DynamicFilter.java`, `SRC_CORE/SequenceNode.java` (SequenceNodeMemory)
**Do:**
1. Add class-level Javadoc on each class: `NOT THREAD SAFE — one instance per left tuple, confined to the evaluating thread`
2. On `SequenceMemory`: document that `matchedMask`, `gateMemory`, `counterMemories`, and `data` are thread-confined fields
3. On `DynamicFilter`: document that `deliveryEpoch` and `activeAdapters` are thread-confined
4. Optionally add `@net.jcip.annotations.NotThreadSafe` if the dependency is available, otherwise use Javadoc only

**Verify:**
- Compiles
- `grep -rn "NOT THREAD SAFE\|NotThreadSafe" SRC_SEQ/Sequence.java SRC/DynamicFilter.java` returns hits
- Code review: documentation only, no runtime cost (Dim 16)

### 7.9 — Immutability verification

**Depends on:** 6.11a, 6.11b, 7.1-7.3
**Files:** all classes under `SRC_SEQ/`, `SRC_SP/`, `SRC_STEPS/`
**Do:**
1. Grep for `private [^f].*[^(]$` (non-final private fields) in all production sequencing classes
2. For each hit: either make it final, or document why it must be mutable (e.g., SequenceMemory.step)
3. Fields that are runtime state (step index, gate memory values) are correctly mutable. Fields that are topology (gate connections, step arrays) must be final.

**Verify:**
- Every topology field is final
- Every runtime-state field is documented as intentionally mutable

---

## Phase 5: Final Performance Validation

### 5.5 — JMH throughput and latency benchmarks

**Depends on:** ALL previous phases complete
**Files:** `TEST/SequencingBenchmark.java` (new, or in a dedicated benchmark module)
**Do:**
1. Create JMH `@Benchmark` methods:
   - `signalThroughput`: events/second through a 3-step AND sequence with 3 filters
   - `stepTransitionLatency`: ns per step advancement on a 5-step sequence
   - `subsequenceOverhead`: throughput with 1-level and 2-level sub-sequences vs flat
   - `loopOverhead`: throughput of 100-iteration loop vs 100 sequential steps
   - `counterOverhead`: throughput with ConditionalSignalCounter in path vs without
2. Record baseline numbers on the PR codebase (before restoration) if available, or on the current restored codebase
3. Document baseline in the benchmark file as comments

**Verify:**
- Benchmarks compile and run (`mvn test -pl <module> -Dtest=SequencingBenchmark`)
- Baseline numbers recorded
- No benchmark shows throughput < 80% of the simplest case (indicates a regression)

### 5.1 — Hot path allocation audit

**Depends on:** ALL previous phases
**Files:** documentation (add as comment or test)
**Do:**
1. Walk the signal dispatch path and list every method call with its allocation status
2. Verify ZeroAllocationTest (6.14a) still passes after all changes

**Verify:**
- ZeroAllocationTest passes
- Audit document matches actual code

### 5.2 — Virtual dispatch count verification

**Depends on:** ALL previous phases
**Files:** documentation
**Do:**
1. Count actual virtual dispatch calls on the hot path
2. Verify count is 3-5 (as predicted in plan §5.2)

**Verify:**
- Count matches prediction or is documented with explanation

---

## Phase 4.6: DSL Layer Extensions

### 4.6a — DSL support for sub-sequences

**Depends on:** 3.2b (sub-sequences working)
**Files:** `drools-model/drools-model/src/main/java/org/drools/model/PatternDSL.java`, `drools-model/drools-model-compiler/...`
**Do:**
1. Add `subsequence()` method to PatternDSL
2. Update KiePackagesBuilder to translate subsequence → SequenceStep
3. Add `PatternDSLSequenceSubsequenceTest.java`

**Verify:**
- Compiles
- New DSL test passes

### 4.6b — DSL support for loops

**Depends on:** 3.3c (LoopController working)
**Files:** PatternDSL, KiePackagesBuilder
**Do:**
1. Add `.loop(predicate)` to sequence DSL
2. Test: sequence with loop via DSL

**Verify:**
- Compiles
- New test passes

### 4.6c — DSL support for counters

**Depends on:** 2.1c (counters working)
**Files:** PatternDSL, KiePackagesBuilder
**Do:**
1. Add `.count(atLeast(N))` etc. to step DSL
2. Test: step with counter via DSL

**Verify:**
- Compiles
- New test passes

### 4.6d — DSL support for action steps

**Depends on:** 3.6 (ActionStep working)
**Files:** PatternDSL, KiePackagesBuilder
**Do:**
1. Add `action(consumer)` to sequence DSL
2. Test: action step via DSL

**Verify:**
- Compiles
- New test passes

---

## Parallelism Map

Chunks that can be done simultaneously (no dependencies between them):

**Batch 1 (start immediately):**
- 1.1a, 1.2, 1.3, 1.4a — all Phase 1 items are independent

**Batch 2 (after Phase 1):**
- 6.11a, 6.11b, 6.6, 7.4, 7.5, 7.11 — independent final-field, naming, and documentation work

**Batch 3 (after 6.11):**
- 6.2, 6.5, 6.8, 6.12, 6.15a — independent JIT/layout/I-cache optimisations

**Batch 4 (after batch 3):**
- 6.1a, 2.1a, 2.2a, 2.2b — bitmask and signal processing work
- 2.3a can run parallel with 2.1a (both modify SequenceMemory but different fields)

**Batch 5 (Phase 2 completion + Phase 3 start — mostly sequential):**
- 2.1b → 2.1c → 2.1d (counter chain)
- 2.3b depends on both 2.3a and 2.1b
- 3.8 → 3.5 → 3.3a → 3.3b → 3.4 (controller chain)
- 3.6, 3.7 can run parallel with controller chain after 3.8

**Batch 6 (Phase 4 — all parallel):**
- 4.1, 4.2, 4.3, 4.5, 4.7 — verification tests + clearParentBit refactor, independent

**Batch 7 (Phase 6b + Phase 7 — mostly parallel):**
- 6.13a, 6.14a — advanced performance, independent
- 7.1 → 7.2 → 7.3 → 7.10a → 7.10b (builder + validation chain)
- 7.4, 7.6-7.7 can run parallel with builders

**Batch 8 (DSL + final validation):**
- 4.6a, 4.6b, 4.6c, 4.6d — independent DSL extensions
- 5.1, 5.2, 5.5 — final performance validation (after all phases complete)
