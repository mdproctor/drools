# Sequencing Restoration — Work Breakdown

Each chunk is the smallest independently verifiable, independently committable unit of work. After each chunk: the codebase compiles, all existing tests pass, and no review dimension is violated.

## Relationship to the Plan

This document is a **checklist**, not a design document. For every chunk:

- **Design rationale, code sketches, and performance analysis** → see the referenced Plan section in `SEQUENCING-RESTORATION-PLAN.md`
- **Execution order, dependencies, and verification criteria** → this document

If the Plan and this document conflict, **the Plan wins**. This document should be regenerated from the Plan if they diverge.

Before implementing any chunk, read its referenced Plan section IN FULL. The chunk description here is deliberately brief — it tells you WHAT to do, not WHY or HOW. The Plan tells you WHY and HOW.

**Notation:**
- **Plan:** links each chunk to its design authority in `SEQUENCING-RESTORATION-PLAN.md`
- **Dims:** Which of the 17 review dimensions to verify (see Plan § Review Dimensions)
- `SRC` = `drools-base/src/main/java/org/drools/base/reteoo`
- `SRC_SEQ` = `SRC/sequencing`
- `SRC_SP` = `SRC_SEQ/signalprocessors`
- `SRC_STEPS` = `SRC_SEQ/steps`
- `SRC_CORE` = `drools-core/src/main/java/org/drools/core/reteoo`
- `TEST` = `drools-test-coverage/test-compiler-integration/src/test/java/org/drools/mvel/integrationtests/phreak/sequencing`

---

## Phase 1: Foundational Performance

### 1.1a — Restore unrolled switch in LogicGateOutputSignalProcessor (consume path)

**Plan:** Phase 1.1 — Restore unrolled switch in LogicGateOutputSignalProcessor
**Gates:** G1, G2, G4, G6, G7
**Depends on:** nothing
**Files:** `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. Change constructor to accept `SignalIndex...` varargs
2. Add `final` fields `gate1`/`index1` through `gate4`/`index4`, plus `final int count` and `final SignalIndex[] signalIndexes`
3. In constructor: extract first 4 entries into dedicated fields, store full array for fallback
4. Replace single-target `consume()` with fall-through switch (see Plan for pattern)
5. All new fields must be `final`

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- All existing sequencing tests pass (backward compatible — all use single-target)
- Code review: no `new` in consume(), no iterator, no lambda (Dims 1, 6, 17)

### 1.1b — Extend clearParentBit for multi-target (consume reversion path)

**Plan:** Phase 1.1 — Restore unrolled switch in LogicGateOutputSignalProcessor
**Gates:** G1, G2, G6, G7
**Depends on:** 1.1a
**Files:** `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. Apply same unrolled switch pattern to `clearParentBit()` (see Plan for pattern)

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- `VetoSignalProcessorTest` still passes
- Code review: same pattern as consume, no allocation (Dims 1, 6)

### 1.2 — Cache ContextEntry and hasDeclarations in DynamicFilter

**Plan:** Phase 1.2 — Cache ContextEntry in DynamicFilter for beta constraints
**Gates:** G1, G2, G4, G6, G7
**Depends on:** nothing (parallel with 1.1a)
**Files:** `SRC/DynamicFilter.java`
**Do:**
1. Add `private final boolean hasDeclarations` field, set in constructor from `constraint.getRequiredDeclarations().length > 0`
2. Replace `constraint.getRequiredDeclarations().length == 0` check in `assertObject()` with `!hasDeclarations`
3. Add `private ContextEntry betaContextEntry` field (initially null)
4. If `hasDeclarations`: call `betaConstraint.createContext()` once in constructor, store in field
5. In `test()` method: replace `betaConstraint.createContext()` call with reuse of `betaContextEntry`

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- Existing tests pass
- Code review: `test()` has ZERO `new` calls (Dim 1); `hasDeclarations` is `final boolean` (Dim 3)

### 1.3 — Restore NOR and NAND gates

**Plan:** Phase 1.3 — Restore NOR and NAND gates
**Gates:** G1, G5, G6, G7
**Depends on:** nothing (parallel with 1.1a, 1.2)
**Files:** `SRC_SP/Gates.java`, `TEST/GatesTest.java`
**Do:**
1. Add `nor()` and `nand()` static methods (see Plan for signatures)
2. Add test methods covering all truth table values including negative longs (bit 63)

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- `GatesTest` passes including new methods
- Code review: static methods, no allocation (Dims 1, 7)

### 1.4a — Cache sequencer reference in SequenceMemory

**Plan:** Phase 1.4 — Audit and eliminate unnecessary method redirections in PR
**Gates:** G1, G3, G6, G7
**Depends on:** nothing (parallel with 1.1a, 1.2, 1.3)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class)
**Do:**
1. Add `private Sequencer sequencer` field to SequenceMemory
2. Set during SequenceMemory creation (passed from SequencerMemoryImpl)
3. Add `public Sequencer getSequencer()` accessor
4. Update callers of `memory.getSequencerMemory().getSequencer()` to use `memory.getSequencer()`

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- All existing tests pass
- Code review: eliminated one getter chain level (Dim 4)

---

## Phase 6a: JIT + Layout (independent of capability restoration)

### 6.11a — Final fields audit: LogicGate

**Plan:** Phase 6.11 — final fields everywhere
**Gates:** G1, G4, G6, G7
**Depends on:** 1.1a
**Files:** `SRC_SP/LogicGate.java`
**Do:**
1. Mark ALL construction-time fields `final` (see Plan for complete list)
2. Refactor any setter-based initialisation to constructor-based

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- All tests pass
- Code review: every non-static instance field on LogicGate has `final` modifier (Dims 3, 17)

### 6.11b — Final fields audit: SignalAdapter, DynamicFilter, SignalProcessor subclasses

**Plan:** Phase 6.11 — final fields everywhere
**Gates:** G1, G4, G6, G7
**Depends on:** 1.2
**Files:** `SRC/SignalAdapter.java`, `SRC/DynamicFilter.java`, `SRC_SP/TerminatingSignalProcessor.java`, `SRC_SP/VetoSignalProcessor.java`, `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. Mark ALL construction-time fields `final` on each class (see Plan for per-class field lists)

**Verify:**
- Compiles
- All tests pass
- Grep: no non-final non-static instance fields remain (Dims 3, 17)

### 6.2 — Hot-field ordering on LogicGate

**Plan:** Phase 6.2 — Hot-field ordering on LogicGate
**Gates:** G1, G4, G6, G7
**Depends on:** 6.11a
**Files:** `SRC_SP/LogicGate.java`
**Do:**
1. Reorder field declarations: HOT first, then WARM, then COLD (see Plan for grouping)
2. Add one-line comment: `// fields ordered hot → cold for cache line packing`

**Verify:**
- Compiles
- All tests pass
- Code review: field order matches hot→warm→cold (Dim 2)

### 6.5 — Pre-compute signalBitMask

**Plan:** Phase 6.5 — Pre-compute signalBitMask to avoid shift on every signal
**Gates:** G1, G2, G3, G4, G6, G7
**Depends on:** 6.11b
**Files:** `SRC/SignalAdapter.java`, `SRC_SP/SignalProcessor.java`, `SRC_SP/LogicGate.java`, `SRC_SP/LogicGateOutputSignalProcessor.java`
**Do:**
1. ⚠ This changes the `SignalProcessor` abstract method signature — see Plan for full ripple effect and affected class list
2. Add `final long signalBitMask` to SignalAdapter
3. Change `consume(int signalBitIndex, ...)` to `consume(long signalBitMask, ...)`
4. Update all implementations and callers (see Plan § affected classes table)

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- ALL sequencing tests pass
- Code review: `LogicGate.consume()` has zero shift operations (Dims 1, 5)

### 6.6 — Package-private register arrays in SequenceMemory

**Plan:** Phase 6.6 — Eliminate per-signal SequenceMemory.getLogicGateMemory() calls
**Gates:** G1, G4, G6, G7
**Depends on:** nothing (parallel with 6.5)
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory), `SRC_SP/LogicGate.java`
**Do:**
1. Change gate memory and matched state fields to package-private
2. In `LogicGate.consume()`: replace getter calls with direct field access
3. Keep getter methods for callers outside the package

**Verify:**
- Compiles
- All tests pass
- Code review: `LogicGate.consume()` has zero method calls for array/field access (Dim 4)

### 6.8 — Common-case-first branching in LogicGate

**Plan:** Phase 6.8 — JIT-friendly branching
**Gates:** G1, G2, G4, G6, G7
**Depends on:** 6.5, 6.6
**Files:** `SRC_SP/LogicGate.java`
**Do:**
1. Restructure `consume()` so the no-match case returns early (see Plan for pattern)
2. Reversion path after the common-case return

**Verify:**
- Compiles
- All tests pass, including VetoSignalProcessorTest
- Code review: first statement after bitmask OR is an early return for no-match (Dim 5)

### 6.1a — Bitmask adapter dispatch: data structure change in DynamicFilter

**Plan:** Phase 6.1 — Replace DynamicFilter's linked-list adapter iteration with bitmask dispatch
**Gates:** G1, G2, G4, G6, G7
**Depends on:** 6.11b
**Files:** `SRC/DynamicFilter.java`, `SRC/SignalAdapter.java`
**Do:**
1. Remove linked-list base classes from DynamicFilter and SignalAdapter
2. Replace `LinkedList<SignalAdapter>` with `SignalAdapter[]` + `long activeAdapters` bitmask
3. Add activate/deactivate using bitmask OR/AND
4. Update `assertObject()` to use bitmask iteration (see Plan for pattern)
5. Preserve epoch guard inside the loop

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- NOTE: drools-core will NOT compile yet — next chunk fixes that
- Code review: zero `getNext()` calls, zero pointer chasing (Dim 2)

### 6.1b — Bitmask adapter dispatch: update SequenceNode and SequencerMemoryImpl

**Plan:** Phase 6.1 — Replace DynamicFilter's linked-list adapter iteration with bitmask dispatch
**Gates:** G1, G2, G4, G6, G7
**Depends on:** 6.1a
**Files:** `SRC_CORE/SequenceNode.java`, `SRC_CORE/sequencing/SequencerMemoryImpl.java`
**Do:**
1. Update AlphaAdapter to use new DynamicFilter bitmask API
2. Update SequenceNodeMemory to store flat arrays instead of linked lists
3. Update adapter activation/deactivation calls

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- ALL existing sequencing tests pass
- Code review: no `LinkedList` imports remain in sequencing files (Dim 2)

### 6.12 — Autoboxing audit

**Plan:** Phase 6.12 — Avoid accidental autoboxing on the hot path
**Gates:** G1, G2, G4, G6
**Depends on:** 6.5
**Files:** all files under `SRC_SEQ/`, `SRC_SP/`, `SRC/DynamicFilter.java`, `SRC/SignalAdapter.java`
**Do:**
1. Grep for `Predicate<Long>`, `Function<Long`, `Consumer<Long>`, `BiPredicate<Long` — NONE allowed
2. Verify `LongBiPredicate` and `LongPredicate` used instead
3. Verify no implicit boxing on signal path

**Verify:**
- Grep returns nothing for boxed functional interfaces
- Code review: all functional interfaces on signal path use primitive specialisations (Dim 7)

---

## Phase 2: Signal Processing Capability Restoration

### 2.1a — Add counter memory arrays to SequenceMemory

**Plan:** Phase 2.1 — Restore ConditionalSignalCounter
**Gates:** G1, G5, G6, G7
**Depends on:** Phase 1 complete, 6.6
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory inner class)
**Do:**
1. Add nullable `long[] counterMemories` and `boolean[] counterMatched` fields (lazy allocation)
2. Add accessors and sizing parameter to constructor
3. Add `resetCounterMemory(int counterIndex)` (see Plan for counter reset semantics)

**Verify:**
- Compiles
- All tests pass (additive — no test uses counters yet)
- Code review: arrays null when counterCount is 0 (Dim 8)

### 2.1b — Implement ConditionalSignalCounter

**Plan:** Phase 2.1 — Restore ConditionalSignalCounter — REDESIGNED for zero-allocation
**Gates:** G1, G2, G3, G5, G6, G7
**Depends on:** 2.1a
**Files:** `SRC_SP/ConditionalSignalCounter.java` (new file)
**Do:**
1. Create class extending `SignalProcessor` (see Plan for the redesigned zero-alloc consume() pattern)
2. Fields: `final int counterIndex`, `final LongPredicate constraint`, `final SignalProcessor output`, `final int outputBitIndex`
3. Static final predicates: `ONE`, `NONE`, `ANY`
4. `consume()`: direct calls only — NO lambda, NO Consumer wrapper
5. `reset()`: calls `memory.resetCounterMemory(counterIndex)`

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- Code review: `consume()` has ZERO `new`, ZERO lambdas, ZERO `Consumer<>` (Dim 1)
- Grep: `grep -n "new \|Consumer\|Supplier\|Function" ConditionalSignalCounter.java` returns nothing

### 2.1c — Wire ConditionalSignalCounter into gate activation and add test

**Plan:** Phase 2.1 — Restore ConditionalSignalCounter
**Gates:** G1, G2, G5, G6, G7
**Depends on:** 2.1b
**Files:** `SRC_SEQ/Sequence.java`, `SRC_CORE/sequencing/SequencerMemoryImpl.java`, `TEST/PhreakSequencerCounterTest.java` (new)
**Do:**
1. In `SequenceMemory.activateSignalAdapter()`: wire counter between adapter and gate when configured
2. Update `SequencerMemoryImpl.getOrCreateSequenceMemory()` to size counter arrays
3. Create tests: `atLeast(3)`, `exactly(1)`, multiple gates with/without counters

**Verify:**
- Compiles
- All existing tests pass
- New `PhreakSequencerCounterTest` passes
- Code review: activateSignalAdapter has no lambda allocation (Dim 1)

### 2.1d — Counter reset on step deactivation

**Plan:** Phase 2.1 — Counter reset on step deactivation (see Plan addendum)
**Gates:** G1, G5, G6, G7
**Depends on:** 2.1c
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory)
**Do:**
1. Extend `resetLogicGateMemory()` to also reset associated counter memory and matched state
2. Ensure deactivateSignalAdapter calls counter reset for counter-wrapped adapters
3. Add loop test: counter `atLeast(3)` inside a LoopController — verify reset per iteration

**Verify:**
- All tests pass including new loop+counter test
- Code review: reset is primitive writes only (Dim 1)

### 2.3a — Pack boolean[] gateMatched into long matchedMask

**Plan:** Phase 2.3 — Pack gate and counter matched state into bitmasks
**Gates:** G1, G2, G4, G5, G6, G7
**Depends on:** 2.1a, 6.6
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory), `SRC_SP/LogicGate.java`
**Do:**
1. Replace `boolean[] gateMatched` with `long matchedMask` (see Plan for accessor patterns)
2. Update all callers of `isLogicGateMatched()` / `setLogicGateMatched()`
3. Reset becomes `matchedMask = 0L` instead of `Arrays.fill`
4. If package-private (6.6): update `LogicGate.consume()` to use `memory.matchedMask` directly

**Verify:**
- Compiles: `mvn compile -pl drools-base,drools-core`
- ALL existing sequencing tests pass
- Code review: no `boolean[]` for gate matched state anywhere (Dim 7)
- `matchedMask` is primitive `long`, not `Long` (Dim 7)

### 2.3b — Pack counter matched state into long counterMatchedMask

**Plan:** Phase 2.3 — Pack gate and counter matched state into bitmasks
**Gates:** G1, G4, G6, G7
**Depends on:** 2.3a, 2.1b
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory), `SRC_SP/ConditionalSignalCounter.java`
**Do:**
1. Replace `boolean[] counterMatched` with `long counterMatchedMask` (same pattern as 2.3a)
2. Update ConditionalSignalCounter and resetCounterMemory

**Verify:**
- Compiles
- ALL sequencing tests pass
- Code review: no `boolean[]` for counter matched state (Dim 7)

### 2.2a — Restore DelayFromActivatedTimer

**Plan:** Phase 2.2 — Restore delay timer strategies
**Gates:** G1, G5, G6, G7
**Depends on:** Phase 1 complete
**Files:** `SRC_SP/LogicGate.java` (inner class)
**Do:**
1. Add `static class DelayFromActivatedTimer implements PropagationTimer` (see Plan for design)
2. Use `ValueResolver.TimerAction` pattern, include monotonicity guard
3. No `System.out.println`

**Verify:**
- Compiles
- All existing tests pass
- Code review: no debug prints, implements `ValueResolver.TimerAction` (Dim 1)

### 2.2b — Restore DelayFromMatchTimer

**Plan:** Phase 2.2 — Restore delay timer strategies
**Gates:** G1, G5, G6, G7
**Depends on:** 2.2a (shares timer action infrastructure)
**Files:** `SRC_SP/LogicGate.java` (inner class)
**Do:**
1. Add `static class DelayFromMatchTimer implements PropagationTimer` (see Plan for design)

**Verify:**
- Compiles
- All tests pass

### 2.2c — Add delay timer tests

**Plan:** Phase 2.2 — Restore delay timer strategies
**Gates:** G1, G6
**Depends on:** 2.2a, 2.2b
**Files:** `TEST/PhreakSequencerDelayTimerTest.java` (new)
**Do:**
1. Test both timer strategies: match-before-timer, timer-before-match, deactivation-cancels-timer

**Verify:**
- All new and existing timer tests pass

---

## Phase 3: State Machine Capability Restoration

### 3.8 — Restore Step interface with onFail and StepFactory

**Plan:** Phase 3.8 — Restore Step interface and StepFactory + Phase 3.9 — Restore failure handling chain
**Gates:** G1, G5, G6, G7
**Depends on:** Phase 2 complete
**Files:** `SRC_STEPS/Step.java`, `SRC_STEPS/AbstractStep.java`
**Do:**
1. Add `onFail()` to Step interface
2. Add `StepFactoryType` enum with 4 types
3. Expand `StepFactory` with switch-based `createStep()`
4. In AbstractStep: add `StepFailureHandler` field with `FailStackFailureHandler` singleton default

**Verify:**
- Compiles
- All existing tests pass
- Code review: `FailStackFailureHandler` is a singleton (Dim 1)

### 3.5 — Restore onStart/onEnd callbacks

**Plan:** Phase 3.5 — Restore onStart/onEnd callbacks on Sequence
**Gates:** G1, G5, G6, G7
**Depends on:** 3.8
**Files:** `SRC_SEQ/Sequence.java`
**Do:**
1. Add nullable `Consumer<SequenceMemory> onStart/onEnd` fields with setters
2. Call from `DefaultController.start()` and `DefaultController.end()` with null-check

**Verify:**
- Compiles
- All existing tests pass
- Code review: null-check before call, Consumer is a field not per-event (Dims 1, 4)

### 3.3a — Add count field to SequenceMemory

**Plan:** Phase 3.3 — Restore LoopController
**Gates:** G1, G5, G6, G7
**Depends on:** 3.5
**Files:** `SRC_SEQ/Sequence.java` (SequenceMemory)
**Do:**
1. Add `private int count` with `getCount()` / `setCount(int)` accessors
2. Reset count to 0 in `clearData()`

**Verify:**
- Compiles
- All tests pass
- Code review: `int count` is primitive (Dim 7)

### 3.3b — Implement LoopController

**Plan:** Phase 3.3 — Restore LoopController
**Gates:** G1, G2, G5, G6, G7
**Depends on:** 3.3a, 3.5
**Files:** `SRC_SEQ/Sequence.java` (new inner class)
**Do:**
1. Implement `LoopController` with `Predicate<SequenceMemory>` (see Plan for complete design including root/sub-sequence handling via `stackDepth > 1` check)
2. `next()`: delegate to `DefaultController.getInstance().next()`
3. `end()`: increment count, test predicate → restart or complete (see Plan § completeSequence)

**Verify:**
- Compiles
- All existing tests pass

### 3.3c — Add LoopController test

**Plan:** Phase 3.3 — Restore LoopController
**Gates:** G1, G6
**Depends on:** 3.3b
**Files:** `TEST/PhreakSequencerSequenceLoopTest.java` (new)
**Do:**
1. Tests: loop 3 times, always-true predicate, false-immediately predicate

**Verify:**
- New test passes
- All existing tests pass

### 3.4 — Implement CompositeController (structural/modifier separation)

**Plan:** Phase 3.4 — Restore CompositeController
**Gates:** G1, G2, G3, G5, G6, G7
**Depends on:** 3.3b
**Files:** `SRC_SEQ/Sequence.java` (new inner class)
**Do:**
1. Implement with `final SequenceController primary` + `final SequenceController[] modifiers` (see Plan for design)
2. `next()`: primary ONLY — modifiers must NOT advance steps
3. `end()`: modifiers first, primary last
4. `start()`/`restart()`: primary first, modifiers after

**Verify:**
- Compiles
- New test: `PhreakSequencerCompositeControllerTest.java` — loop+timeout combo
- Code review: `next()` calls `primary.next()` ONLY (Dim 15)
- Code review: `end()` runs modifiers BEFORE primary (Dim 13)
- Code review: modifier iteration uses `for (int i = 0; ...)` (Dim 6)

### 3.1a — Restore sub-sequence stack in SequencerMemory interface

**Plan:** Phase 3.1 — Restore sub-sequence stack in SequencerMemory
**Gates:** G1, G5, G6, G7
**Depends on:** 3.3b
**Files:** `SRC_SEQ/SequencerMemory.java`
**Do:**
1. Add `pushSequence()`, `popSequence()`, `getCurrentSequence()`, `getStackDepth()`
2. Keep existing PR methods

**Verify:**
- Compiles: `mvn compile -pl drools-base` (interface only)

### 3.1b — Implement sub-sequence stack in SequencerMemoryImpl

**Plan:** Phase 3.1 — Restore sub-sequence stack in SequencerMemory
**Gates:** G1, G5, G6, G7
**Depends on:** 3.1a
**Files:** `SRC_CORE/sequencing/SequencerMemoryImpl.java`
**Do:**
1. Add `ArrayList<SequenceMemory> sequenceStack = new ArrayList<>(4)`
2. Implement stack operations

**Verify:**
- Compiles
- All existing tests pass
- Code review: ArrayList pre-sized to 4 (Dim 1)

### 3.2 — Implement SequenceStep

**Plan:** Phase 3.2 — Restore SequenceStep
**Gates:** G1, G2, G5, G6, G7
**Depends on:** 3.1b, 3.8
**Files:** `SRC_STEPS/SequenceStep.java` (new file)
**Do:**
1. Extend AbstractStep with `final Sequence childSequence`
2. `activate()`: get/create child memory, push onto stack, start child (see Plan — reuse existing memory on re-activation, don't allocate new CircularArrayList each time)
3. `deactivate()`: pop from stack

**Verify:**
- Compiles
- Code review: `childSequence` is `final` (Dim 17); reuses memory on re-activation (Dim 1)

### 3.2b — SequenceStep test

**Plan:** Phase 3.2 — Restore SequenceStep + Phase 4.4 — Sequencer.populateSequences()
**Gates:** G1, G5, G6
**Depends on:** 3.2
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (new), `SRC_SEQ/Sequencer.java`
**Do:**
1. Restore `populateSequences()` recursive walk (see Plan § 4.4)
2. Tests: parent→sub→parent traversal, nested sub-sequences, sub-sequence + veto

**Verify:**
- New tests pass
- All existing tests pass

### 3.6 — Implement ActionStep

**Plan:** Phase 3.6 — Restore ActionStep
**Gates:** G1, G5, G6, G7
**Depends on:** 3.8
**Files:** `SRC_STEPS/ActionStep.java` (new), `TEST/PhreakSequencerActionTest.java` (new)
**Do:**
1. Extend AbstractStep with `final Consumer<SequenceMemory> action`
2. `activate()`: call action, then auto-advance (see Plan for design)

**Verify:**
- New test passes
- Code review: Consumer is a final field, not per-event (Dim 1)

### 3.7 — Implement AggregatorStep

**Plan:** Phase 3.7 — Restore AggregatorStep
**Gates:** G1, G5, G6, G7
**Depends on:** 3.2, 3.5
**Files:** `SRC_STEPS/AggregatorStep.java` (new), `TEST/PhreakSequencerAggregatorTest.java` (new)
**Do:**
1. Extend SequenceStep, wire `childSequence.setOnEnd(consumer)` in constructor

**Verify:**
- New test passes
- Code review: onEnd consumer set at construction (Dim 1)

### 3.9 — Update StepFactory for all 4 step types

**Plan:** Phase 3.8 — Restore Step interface and StepFactory
**Gates:** G1, G5, G6, G7
**Depends on:** 3.6, 3.7, 3.2
**Files:** `SRC_STEPS/Step.java` (StepFactory)
**Do:**
1. Update StepFactory switch to handle all 4 types

**Verify:**
- Compiles
- All tests pass
- Code review: switch-based factory, no reflection (Dim 6)

---

## Phase 4: Architectural Alignment

All chunks in this phase can be done **IN PARALLEL** (no inter-dependencies).

### 4.1 — Verify VetoSignalProcessor + sub-sequences

**Plan:** Phase 4.1 — VetoSignalProcessor + sub-sequences
**Gates:** G1, G6
**Depends on:** 3.2b
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (add test method)
**Do:**
1. Test: veto in sub-sequence restarts only sub-sequence, not parent

**Verify:**
- New test passes

### 4.2 — Verify gate reversion + counters

**Plan:** Phase 4.2 — Gate reversion + counters
**Gates:** G1, G6
**Depends on:** 2.1c
**Files:** `TEST/PhreakSequencerCounterTest.java` (add test method)
**Do:**
1. Test: XOR gate with counter. Verify counter is monotonic (not decremented on reversion)

**Verify:**
- New test passes

### 4.3 — Verify epoch guard + sub-sequence push

**Plan:** Phase 4.3 — Epoch guard + sub-sequence push
**Gates:** G1, G6
**Depends on:** 3.2b
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (add test method)
**Do:**
1. Test: sub-sequence push during assertObject. Triggering event must NOT fire into new adapters.

**Verify:**
- New test passes

### 4.5 — Verify per-filter data isolation across sub-sequences

**Plan:** Phase 4.5 — Per-filter data model across sub-sequence boundaries
**Gates:** G1, G6
**Depends on:** 3.2b
**Files:** `TEST/PhreakSequencerSubsequenceTest.java` (add test method)
**Do:**
1. Test: parent and child both use filter slot 0. Verify no interference.

**Verify:**
- New test passes

### 4.7 — Move clearParentBit to SignalProcessor base class

**Plan:** Phase 4.7 — Move clearParentBit to SignalProcessor base class
**Gates:** G1, G2, G3, G6, G7
**Depends on:** 1.1b
**Files:** `SRC_SP/SignalProcessor.java`, `SRC_SP/LogicGateOutputSignalProcessor.java`, `SRC_SP/LogicGate.java`
**Do:**
1. Add default no-op `clearParentBit()` on `SignalProcessor`
2. Override in `LogicGateOutputSignalProcessor`
3. Remove all `instanceof` checks in `LogicGate`

**Verify:**
- Compiles: `mvn compile -pl drools-base`
- ALL tests pass, especially `VetoSignalProcessorTest`
- `grep -rn "instanceof.*LogicGateOutputSignalProcessor" SRC_SP/LogicGate.java` returns nothing (Dim 6)

---

## Phase 6b: Advanced Performance

### 6.13a — DynamicFilter linked list → bitmask (Tier 1)

**Plan:** Phase 6.13 — Constraint evaluation: eliminate linear scan (Tier 1)
**Gates:** G1, G2, G4, G6, G7
**Depends on:** 6.1b
**Files:** `SRC_CORE/SequenceNode.java`
**Do:**
1. Replace `LinkedList<DynamicFilter>[]` with `long[] activeFilterMask` + `int[][] adapterFilterIndexes`
2. Update AlphaAdapter.assertObject to iterate via bitmask (see Plan for pattern)
3. Update filter activation/deactivation to set/clear bitmask bits

**Verify:**
- Compiles
- All tests pass
- Code review: no LinkedList import in SequenceNode (Dim 2)

### 6.7 — Cache activeFilters reference in AlphaAdapter

**Plan:** Phase 6.7 — Avoid activeFilters array re-read in SequenceNode.AlphaAdapter
**Gates:** G1, G4, G6, G7
**Depends on:** 6.13a
**Files:** `SRC_CORE/SequenceNode.java` (AlphaAdapter inner class)
**Do:**
1. In `AlphaAdapter.assertObject()`, cache the `activeFilters` reference (or `activeFilterMask` after 6.13a) in a local variable before the tuple iteration loop
2. Use the local reference inside the loop instead of re-reading from the memory object per tuple

**Verify:**
- Compiles
- All tests pass
- Code review: the array/mask reference is read once into a local, not re-read per iteration (Dim 2)

### 6.13b — Hash-indexed constraint pre-screening (Tier 2, optional)

**Plan:** Phase 6.13 — Constraint evaluation: Tier 2 (hash-indexed pre-screening)
**Gates:** G1, G4, G6, G7, G10
**Depends on:** 6.13a
**Files:** `SRC_CORE/SequenceNode.java` or new `ConstraintIndex.java`
**Do:**
1. Build static hash table at construction: `hash(fieldValue) → filterBitmask` for equality constraints
2. In `assertObject()`: if index exists, hash-lookup → AND with activeFilterMask → evaluate only remaining candidates
3. Index is null for adapters with ≤4 filters — zero overhead at small scale

**Note:** This chunk is OPTIONAL — only implement when profiling shows ≥5 active filters per adapter as a bottleneck. The plan marks this as Tier 2. If skipped, document why.

**Verify:**
- Compiles
- All tests pass (index is null for small test cases — no behavior change)
- New test: adapter with 10+ filters, verify only matching filters are evaluated
- Code review: hash table is built once at construction, never rebuilt (Dim 10)

### 6.15a — DynamicFilter beta path split

**Plan:** Phase 6.15 — Instruction cache (specific application)
**Gates:** G1, G4, G6, G7
**Depends on:** 1.2
**Files:** `SRC/DynamicFilter.java`
**Do:**
1. Extract beta iteration path into `private void assertObjectBeta(...)`
2. Alpha path stays inline in `assertObject()`

**Verify:**
- Compiles
- All tests pass
- Code review: `assertObject()` body is shorter (Dim 9)

### 6.14a — GC zero-allocation validation test

**Plan:** Phase 6.14 — GC pressure — validate zero-allocation invariant
**Gates:** G1, G4, G10
**Depends on:** All Phases 1-3 complete
**Files:** `TEST/ZeroAllocationTest.java` (new)
**Do:**
1. Warm JIT (10,000 signals), force GC, measure `ThreadMXBean.getThreadAllocatedBytes()`, process 100,000 signals, assert delta < 1024 bytes

**Verify:**
- Test passes. If it fails: identifies which allocation was introduced — fix before proceeding.

### 6.10 — Inlining depth verification

**Plan:** Phase 6.10 — Inlining depth budget
**Gates:** G1, G4, G6
**Depends on:** 3.4
**Files:** documentation (comment in `Sequence.java`)
**Do:**
1. Count actual inlining depth with CompositeController
2. If > 9: consider unrolling first controller call
3. Document depth count

**Verify:**
- Depth count documented

### 6.9 — Document monomorphic call sites

**Plan:** Phase 6.9 — Monomorphic call site preservation
**Gates:** G1, G4, G6
**Depends on:** all signal processor types exist
**Files:** `SRC_SP/SignalProcessor.java` (comment)
**Do:**
1. Add call site analysis table from Plan as comment

**Verify:**
- Comment exists and is accurate

---

## Phase 7: API + UX

### 7.1 — LogicGate builder

**Plan:** Phase 7.1 — LogicGate builder
**Gates:** G1, G4, G6, G7
**Depends on:** 6.11a
**Files:** `SRC_SP/LogicGate.java` (add inner Builder class)
**Do:**
1. Fluent builder with validation at `build()` (see Plan for API design)

**Verify:**
- Compiles
- New `LogicGateBuilderTest.java` passes
- Builder validation throws on invalid input

### 7.2 — LogicCircuit builder

**Plan:** Phase 7.2 — LogicCircuit builder
**Gates:** G1, G4, G6, G7
**Depends on:** 7.1
**Files:** `SRC_SP/LogicCircuit.java`
**Do:**
1. Tree-structured builder (see Plan for API design)
2. Auto-assigns gate indices, creates wiring

**Verify:**
- Compiles
- New `LogicCircuitBuilderTest.java` passes

### 7.3 — Sequence builder

**Plan:** Phase 7.3 — Sequence builder
**Gates:** G1, G4, G6, G7
**Depends on:** 7.2, 3.9
**Files:** `SRC_SEQ/Sequence.java`
**Do:**
1. Fluent builder (see Plan for API design)
2. Auto-creates Step subtypes, auto-composes controllers

**Verify:**
- Compiles
- New `SequenceBuilderTest.java` passes

### 7.4 — State machine lifecycle diagram

**Plan:** Phase 7.4 — State machine lifecycle
**Gates:** G1, G6
**Depends on:** nothing
**Files:** `SRC_SEQ/Sequence.java`
**Do:**
1. Add ASCII state diagram from Plan as comment at top of class

**Verify:**
- Comment exists and matches Plan

### 7.5 — Naming consistency pass

**Plan:** Phase 7.5 — Consistent naming
**Gates:** G1, G6, G7
**Depends on:** nothing
**Files:** `SRC_SP/TerminatingSignalProcessor.java`, `SRC_SEQ/Sequence.java`
**Do:**
1. Apply naming changes from Plan

**Verify:**
- Compiles
- All tests pass

### 7.6-7.7 — Step and filter labels

**Plan:** Phase 7.6 + Phase 7.7
**Gates:** G1, G2, G6, G7
**Depends on:** 7.3
**Files:** `SRC_SEQ/Sequence.java`, `SRC/DynamicFilterProto.java`
**Do:**
1. Add optional labels for steps and filters (used in toString() only — never on signal path)

**Verify:**
- Compiles
- All tests pass
- Code review: label fields never accessed in assertObject/consume/receive (Dim 1)

### 7.8 — Builder error messages

**Plan:** Phase 7.8 — Error messages in builders
**Gates:** G1, G6
**Depends on:** 7.1, 7.2, 7.3
**Files:** all builder classes
**Do:**
1. Each `build()` throws `IllegalArgumentException` with contextual messages (see Plan for examples)

**Verify:**
- Tests for each error condition

### 7.10a — Topology validation: cycle detection

**Plan:** Phase 7.10 — Topology validation at build time
**Gates:** G1, G6
**Depends on:** 7.1, 7.2
**Files:** builder classes
**Do:**
1. Cycle detection in gate graphs + sub-sequence recursion detection (see Plan for details)

**Verify:**
- Tests for cyclic/recursive topologies throw
- Valid topologies pass
- Code review: validation at build time only (Dim 10)

### 7.10b — Topology validation: bounds and reachability

**Plan:** Phase 7.10 — Topology validation at build time
**Gates:** G1, G6
**Depends on:** 7.10a
**Files:** builder classes
**Do:**
1. Filter index bounds check, unreachable step warning (see Plan for details)

**Verify:**
- Tests for out-of-bounds filterIndex throw
- Unreachable steps produce warning
- All existing tests pass

### 7.11 — Thread-safety documentation

**Plan:** Phase 7.11 — Thread-safety documentation
**Gates:** G1, G6
**Depends on:** nothing (parallel with any Phase 7 work)
**Files:** `SRC_SEQ/Sequence.java`, `SRC_CORE/sequencing/SequencerMemoryImpl.java`, `SRC/DynamicFilter.java`, `SRC_CORE/SequenceNode.java`
**Do:**
1. Add `NOT THREAD SAFE` Javadoc on each class (see Plan for wording)

**Verify:**
- `grep -rn "NOT THREAD SAFE" SRC_SEQ/ SRC/DynamicFilter.java` returns hits
- Code review: documentation only (Dim 16)

### 7.9 — Immutability verification

**Plan:** Phase 7.9 — Immutable gate topology
**Gates:** G1, G4, G6, G11
**Depends on:** 6.11a, 6.11b, 7.1-7.3
**Files:** all classes under `SRC_SEQ/`, `SRC_SP/`, `SRC_STEPS/`
**Do:**
1. Grep for non-final private fields. Each hit: make final or document as intentionally mutable runtime state.

**Verify:**
- Every topology field is final
- Every mutable field is documented

---

## Phase 5: Final Performance Validation

### 5.5 — JMH throughput and latency benchmarks

**Plan:** Phase 5.5 — Throughput and latency benchmarks
**Gates:** G1, G10
**Depends on:** ALL previous phases complete
**Files:** `TEST/SequencingBenchmark.java` (new)
**Do:**
1. Create JMH benchmarks (see Plan for the 5 specific measurements)
2. Record baseline numbers

**Verify:**
- Benchmarks compile and run
- Baseline numbers recorded
- No benchmark < 80% of simplest case

### 5.1 — Hot path allocation audit

**Plan:** Phase 5.1 — Hot path object creation audit
**Gates:** G2, G4, G10
**Depends on:** ALL previous phases
**Do:**
1. Walk signal dispatch path, verify zero allocation
2. Verify ZeroAllocationTest (6.14a) still passes

**Verify:**
- ZeroAllocationTest passes
- Audit matches actual code

### 5.2 — Virtual dispatch count verification

**Plan:** Phase 5.2 — Virtual dispatch count on hot path
**Gates:** G3, G4
**Depends on:** ALL previous phases
**Do:**
1. Count actual virtual dispatch calls on hot path
2. Verify count is 3-5

**Verify:**
- Count matches prediction or is documented with explanation

---

## Phase 4.6: DSL Layer Extensions

### 4.6a — DSL support for sub-sequences

**Plan:** Phase 4.6 — DSL layer extensions for restored capabilities
**Gates:** G1, G5, G6, G7
**Depends on:** 3.2b
**Files:** `drools-model/.../PatternDSL.java`, `drools-model-compiler/...`
**Do:**
1. Add `subsequence()` method. Existing `sequence()` calls must remain unchanged (backward compat — see Plan § 4.6).
2. Update KiePackagesBuilder
3. Add `PatternDSLSequenceSubsequenceTest.java`

**Verify:**
- Compiles
- New DSL test passes
- Existing PatternDSL sequence tests still pass (backward compatibility)

### 4.6b — DSL support for loops

**Plan:** Phase 4.6 — DSL layer extensions for restored capabilities
**Gates:** G1, G5, G6, G7
**Depends on:** 3.3c
**Files:** PatternDSL, KiePackagesBuilder
**Do:**
1. Add `.loop(predicate)` to sequence DSL

**Verify:**
- Compiles
- New test passes

### 4.6c — DSL support for counters

**Plan:** Phase 4.6 — DSL layer extensions for restored capabilities
**Gates:** G1, G5, G6, G7
**Depends on:** 2.1c
**Files:** PatternDSL, KiePackagesBuilder
**Do:**
1. Add `.count(atLeast(N))` to step DSL

**Verify:**
- Compiles
- New test passes

### 4.6d — DSL support for action steps

**Plan:** Phase 4.6 — DSL layer extensions for restored capabilities
**Gates:** G1, G5, G6, G7
**Depends on:** 3.6
**Files:** PatternDSL, KiePackagesBuilder
**Do:**
1. Add `action(consumer)` to sequence DSL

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
