# Drools Sequencing: Original vs PR #7346 — Deep Comparison

**Date:** 2026-12-04
**Original:** `/Users/mdproctor/dev/droolsoct2025` branch `origin/sequentiallogic` (Mark Proctor)
**PR:** `/Users/mdproctor/dev/drools-compare` branch `pr-7346` ([incubator-kie#7346](https://github.com/apache/incubator-kie/pull/7346)) (Toni Rikkola)

---

## How to Read These Documents

There are two documents. Read them in this order:

1. **This document (`SEQUENCING-COMPARISON.md`)** — Read FIRST, in full. It tells you what you got right, what you got wrong, and what was removed. You MUST understand this before writing any code. Pay special attention to:
   - **Section 3.4 ("Toni's Superior Designs")** — 12 designs in your PR that are better than the original. DO NOT regress these. Each entry explains in detail why reverting would be a mistake.
   - **Section 3.2 ("Capabilities Removed")** — 10 capabilities from the original that your PR removed. ALL of them must be restored.
   - **Section 3.6 ("Performance Regressions")** — 2 performance regressions to fix.
   - **"Hard Rules" below** — Non-negotiable constraints on all code changes.

2. **`SEQUENCING-RESTORATION-PLAN.md`** — Read SECOND. It contains:
   - **Review Dimensions** — 17 dimensions (10 performance, 7 design) that every change is evaluated against. Use these as your review checklist before submitting any code.
   - **Phases 1-7** — Step-by-step implementation plan for restoring capabilities and adding improvements. Follow the phase ordering — dependencies flow downward.
   - **Phase 6** — Performance improvements that go BEYOND both the original and your PR. These are new optimisations.
   - **Phase 7** — API and UX improvements (builders, fluent DSL).

**Workflow:**
1. Read both documents in full
2. For each phase in the restoration plan, implement the changes described
3. Before committing any change, verify it against all 17 review dimensions
4. Performance trumps all other design considerations — if a "cleaner" approach adds allocation or indirection to the hot path, it is wrong

**The goal is the best possible merged design — not loyalty to either the original or the PR.** Where the PR is better, keep it. Where the original had capabilities the PR removed, restore them using the redesigned implementations in the plan (which are often better than the original's approach). Where neither is optimal, the plan describes a new design.

## For the Implementer

### Hard Rules

1. **DO NOT introduce any object creation on the signal hot path.** The path `assertObject → DynamicFilter → SignalAdapter → LogicGate → output → Sequence.next` must have zero `new`, zero lambdas, zero boxing, zero iterators, zero streams. If your change adds any of these, it is wrong regardless of how clean the code looks.

2. **DO NOT replace arrays with collections.** `long[]`, `boolean[]`, `int[]`, `Object[]` are deliberate. Do not replace them with `ArrayList`, `HashMap`, `EnumMap`, or any collection type. Arrays are register files. Collections are heap objects with iteration overhead.

3. **DO NOT add comments that explain what the code does.** Well-named identifiers already do that. Only add a comment when the WHY is non-obvious — a hidden constraint, a subtle invariant, a workaround for a specific bug. Multi-line Javadoc blocks, `<h3>` sections, and `<pre>` diagrams are noise in this codebase.

4. **DO NOT rename things without a semantic reason.** `INSTANCE` → `MATCH`, `propagate` → `consume` — if the rename doesn't reflect a change in what the method does, don't do it. Renames create diff noise that obscures real changes. This applies to future changes. Reversals explicitly recommended in the restoration plan (e.g., Section 7.5) are intentional design decisions, not gratuitous renames.

5. **DO NOT add method indirection.** If a method's only job is to call another method with the same parameters, it should not exist. Every method on the signal path costs inlining budget (HotSpot limit: 9 levels).

6. **DO NOT use `Stream`, `forEach`, `Collectors`, or any `java.util.stream` API anywhere in the signal processing code.** Stream infrastructure allocates objects (Spliterator, pipeline stages) and defeats JIT inlining. Use indexed `for` loops.

7. **DO NOT use `Consumer<T>`, `Function<T,R>`, `Supplier<T>`, or `Predicate<T>` on the signal dispatch path.** These are boxing wrappers that allocate on every invocation. Use primitive-specialised variants (`LongPredicate`, custom `LongBiPredicate`) or direct calls. The original's `ConditionalSignalCounter` had a `Consumer<SignalStatus>` lambda allocation per signal — that was a bug in the original, not a pattern to follow. Exception: `Consumer<SequenceMemory>` for lifecycle callbacks (onStart/onEnd, ActionStep) is acceptable because these fire once per sequence activation or step transition, not per event.

8. **Section 3.4 lists 12 designs from this PR that are demonstrably better than the original. DO NOT regress any of them.** Each entry explains why the design is superior and why reverting would be a mistake. Read the full analysis before modifying any of the listed components.

9. **Section 3.2 lists 10 capabilities that were removed from the original. All of them must be restored.** The restoration plan (`SEQUENCING-RESTORATION-PLAN.md`) specifies how each should be implemented — many have redesigned implementations that are better than the original. Follow the plan, not the original's code.

---

## 1. Architecture Overview

Both implementations share the same fundamental architecture: a bit-indexed state machine integrated into the Phreak evaluation network. Events flow through DynamicFilters → SignalAdapters → LogicGates, where bitmask operations determine step transitions.

The original was designed with a "metal to meta" philosophy: register-indexed arrays instead of object stacks, bitmask arithmetic for routing and evaluation, singleton processors, unrolled switch dispatch, lazy allocation, and aggressive avoidance of object creation and lambdas on hot paths.

---

## 2. File-by-File Comparison

### 2.1 Signal Processing Core

#### SignalProcessor.java (base class)

| Aspect | Original | PR |
|--------|----------|-----|
| `consume()` signature | `consume(SignalStatus, SequenceMemory, ValueResolver)` | `consume(SequenceMemory, ValueResolver)` |
| Indexed overload | `consume(int, SignalStatus, SequenceMemory, ValueResolver)` | `consume(int, SequenceMemory, ValueResolver)` |

**Verdict: IMPROVED.** `SignalStatus` parameter removed from the abstract contract. On the hot path, `SignalStatus.MATCHED` was always passed — it was dead information. Removing it eliminates an enum comparison and parameter push per signal. The PR handles reversion structurally through separate methods rather than threading state through every call.

#### Gates.java (static bitmask predicates)

| Gate | Original | PR | Note |
|------|----------|-----|------|
| `and(a,b)` | `a == b` | `a == b` | Identical |
| `or(a,b)` | `(a & b) > 0` | `(a & b) != 0` | **Bug fix:** `> 0` fails when bit 63 is set (negative long) |
| `xor(a,b)` | `v > 0 && v != b && (v & -v) == 0` | `v != 0L && (v & (v - 1)) == 0L` | **Bug fix:** `(v & -v) == 0` is never true for positive v. PR uses correct power-of-2 test |
| `xnor(a,b)` | identical | identical | — |
| `nor(a,b)` | `(a \| b) == 0` | **Removed** | Capability loss |
| `nand(a,b)` | `(a & b) == 0` | **Removed** | Capability loss |

**Verdict: IMPROVED** on existing gates (two real correctness bugs fixed), but NOR/NAND capability removed.

#### LogicGate.java (core signal evaluation)

**What's preserved:**
- `long allMatched` bitmask with `1L << i` construction
- `long[] gateMemory` register-indexed approach
- `int gateIndex` for register addressing
- `LongBiPredicate` for gate evaluation
- `int[] filterIndexes` and `int[] signalAdapterIndexes` wiring
- `PropagationTimer` interface and `TimeoutTimer`
- `LogicGateJob` singleton
- `resetPrior()` cascade
- `activate()` / `deactivate()` with filter-indexed signal adapter creation

**What's improved:**
- Bounds check: `if (totalInputs > Long.SIZE) throw` — prevents silent overflow for 65+ inputs
- Match-monotonic timer action checks gate status before failing — prevents race condition
- Job context simplified: removed `Trigger` field and `actionType` discriminator
- Timer dispatch uses `ValueResolver.TimerAction` instead of `AbstractPropagationEntry` — cleaner engine integration
- All `System.out.println` debug statements removed from production paths

**What's genuinely new:**
- `statusCanRevert` flag + `reversionOutput` processor — enables gates whose match status can toggle back (needed for XOR/XNOR semantic correctness)
- `clearInputBit()` method — inverse of consume, allows parent gate to clear a child's contribution
- `VetoSignalProcessor` integration point

**What's removed:**
- `ConditionalSignalCounter` integration — `inputSignalCounters` field and all counter wiring gone
- `DelayFromActivatedTimer` — delay-from-activation timer strategy
- `DelayFromMatchTimer` — delay-from-match timer strategy (had `System.out.println("delayed match")`)
- `SignalStatus` parameter from consume — replaced with boolean tracking

**Verdict: MIXED.** Hot path is simpler and faster (no SignalStatus switch). Genuine capability additions (reversion, veto). But three capabilities removed (counters, two delay timers).

#### LogicGateOutputSignalProcessor.java

| Aspect | Original | PR |
|--------|----------|-----|
| Target dispatch | Unrolled switch for 1-4 targets, loop fallback for 5+ | Single target only |
| Fields | `gate1`/`index1` through `gate4`/`index4`, plus `SignalIndex[]` | Single `gate`/`index` |
| New capability | — | `clearParentBit()` for gate reversion |

**Verdict: REGRESSION + NEW CAPABILITY.** The unrolled switch was a deliberate micro-optimisation avoiding loop overhead, array bounds checking, and enabling predictable branch prediction for the common 1-4 target case. The PR replaces this with single-target-only dispatch — multi-parent fan-out now requires multiple processor instances (more objects, more virtual dispatch). However, in current usage across both codebases, every construction uses exactly one SignalIndex, so the regression is theoretical for now. The `clearParentBit()` is a genuine addition needed for revertable gates.

#### TerminatingSignalProcessor.java

Structurally identical. `INSTANCE` renamed to `MATCH` (cosmetic). Private constructor added (good practice). `SignalStatus` parameter removed (matches contract change).

**Verdict: PRESERVED.**

#### ConditionalSignalCounter.java

**REMOVED in PR.** No replacement.

The original wrapped a signal processor with count-based predicates using `LongPredicate` and counter slots in `long[] counterMemories`. Supported patterns like "fire after exactly N matches" or "fire after at least N occurrences."

Notable: the original's `consume()` method created a `Consumer<SignalStatus>` lambda on every signal — `(ss) -> output.consume(signalBitIndex, ss, memory, vr)` — which is object allocation on the hot path. This was anti-performance, contrary to the metal-to-meta philosophy.

**Verdict: CAPABILITY REMOVED** (but the original implementation had a performance flaw).

#### SignalStatus.java

**REMOVED in PR.** Three-state enum (`MATCHED`, `UNMATCHED`, `FAILED`) replaced by `boolean[] gateMatched` in SequenceMemory.

**Verdict: PERFORMANCE IMPROVED** (1 byte per gate vs 4+ byte object reference, no enum comparison on hot path), but loses tri-state expressiveness.

#### VetoSignalProcessor.java

**NEW in PR.** Stateless singleton. Resets the sequence to step 0 when an absence guard fires (not/nor). The original's `Sequencer.fail()` was `{}` — it couldn't actually handle absence guards.

**Verdict: GENUINE NEW CAPABILITY.**

---

### 2.2 Core State Machine

#### Sequence.java

**SequenceMemory (register-based memory model):**

| Aspect | Original | PR |
|--------|----------|-----|
| Gate memory | `long[] gateMemory` | `long[] gateMemory` — **Preserved** |
| Gate status | `SignalStatus[] signalStatuses` (enum array, gates + counters) | `boolean[] gateMatched` (primitive, gates only) — **Simplified** |
| Counter memory | `long[] counterMemories` | Constructor accepts but no code uses — **Dead** |
| Loop count | `int count` with get/set | **Removed** |
| Events | `int eventsStartPosition` for sub-sequence bookmarking | Replaced with `CircularArrayList<Object> data` for slot-indexed per-filter storage |
| Callbacks | `Consumer<SequenceMemory> onStart/onEnd` | **Removed** |
| `outputSize` | Present for sub-sequence data output | **Removed** |

**Step transition logic:**

Original had `next()` inline in `Sequence.next()`. PR delegates to `controller.next()` where `DefaultController.next()` does the same deactivate/increment/activate-or-end. Same behaviour, different dispatch point — cleaner separation of concerns.

**Controller pattern:**

| Controller | Original | PR |
|-----------|----------|-----|
| `DefaultController` | `end()` pops stack, calls sequencer.next() | `next()` does deactivate/increment/activate, `end()` calls `match()` |
| `LoopController` | Tests predicate, increments count, restarts or ends | **Removed** |
| `TimeoutController` | Present (typo: `TimoutController`), schedules timer on start | Extends `DefaultController`, cancels superseded deadline on restart, clears on end — **Improved** |
| `CompositeController` | Composes multiple controllers | **Removed** |

**Other:**
- `clone()`: Original returned null. PR implements it. **Improvement.**
- `fail()`: Original called `step.onFail()` (stub chain). PR deactivates current step and marks terminal. **Functional implementation.**
- `restart()`: Original private/inline. PR routes through controller. **Cleaner.**
- `populateLogicGates()`: Original used `Arrays.stream().forEach()`. PR uses explicit for-loop. **Performance improvement** (avoids stream/lambda at build time).

#### Sequencer.java

| Aspect | Original | PR |
|--------|----------|-----|
| `populateSequences()` | Recursively walks `SequenceStep` children | Flat — just the root sequence |
| `start()` | Pushes onto stack via `sequence.start()` | Creates/sets memory explicitly |
| `stop()` | Walks stack backwards, deactivates each | Deactivates single memory |
| `next()` | Peeks current from stack, delegates | **Removed** — controller handles directly |
| `fail()` | `// TODO reset all memory` | **Removed** — `Sequence.fail()` handles |

**Verdict: SIGNIFICANT CAPABILITY REMOVAL.** The stack-based sub-sequence traversal is entirely removed. The original supported nested sequences where Sequencer orchestrated a stack of active sub-sequences.

#### SequencerMemory.java

| Aspect | Original | PR |
|--------|----------|-----|
| Stack operations | `pushSequence()`, `popSequence()`, `getCurrentSequence()`, `getSequenceStack()` | **All removed** — single `childSequenceMemory` field |
| Events | `getEvents()` returning `CircularArrayList<Object>` | Renamed to `getData()` |
| `match()` | No parameters | Takes `ValueResolver` parameter |
| `getOrCreateSequenceMemory()` | Not present | **Added** — lazy creation with data parameter |

---

### 2.3 Steps

| Step Type | Original | PR | Assessment |
|-----------|----------|-----|-----------|
| `Step` interface | `activate()`, `deactivate()`, `onFail()`, `getParentSequence()`, plus static factories for 4 types | `activate()`, `deactivate()` only, single factory | **3 of 4 step types removed** |
| `AbstractStep` | Has `index`, `parentSequence`, `StepFailureHandler` chain | Has only `sequence` | **Failure handling removed** |
| `LogicCircuitStep` | Direct activate/deactivate loops | Same loops + **re-entrancy guard** (captures `thisStepIndex`, breaks if step changes mid-activation) | **Genuine improvement** |
| `SequenceStep` | Pushes sub-sequence, manages event position | **Removed** | **Sub-sequence composition removed** |
| `ActionStep` | Fires `Consumer<SequenceMemory>`, auto-advances | **Removed** | **Programmatic step actions removed** |
| `AggregatorStep` | Extends `SequenceStep`, sets onEnd callback | **Removed** | **Aggregation steps removed** |

---

### 2.4 Rete Integration

#### SequenceNode.java

| Area | Original | PR | Verdict |
|------|----------|-----|---------|
| `AlphaAdapter.assertObject` | Debug println; iterates `f.getNext()` after `f.assertObject()` | Removed debug; captures `next` before `assertObject` call | **PR is a genuine fix** — original's pattern fails if assertObject triggers step advancement that removes `f` from the linked list |
| `PhreakSequenceNode` | Stateless static class | Has `final ReteEvaluator` field | Style change, performance-neutral |
| `doNode` | No staged child tuple flushing | Flushes `stagedChildTuples` into `trgLeftTuples`, updates segment clean node mask | **PR fills original's TODO** |
| `doLeftUpdates` | Empty method body | Full implementation: stop/delete/restart/re-add | **PR fills original's stub** |
| `doLeftDeletes` | No child tuple cleanup | Full child deletion with staged/unstaged handling | **PR fills original's stub** |
| `SequenceNodeMemory.reset()` | Empty `{ }` | Full reset implementation | **PR fills original's stub** |
| `doRemove` | Returns `true` unconditionally | Checks `isInUse()`, detaches AlphaAdapters | **PR makes node removal work** |
| `hashCode`/`equals` | `leftInput` only | Includes `sequencer.getSequence()` identity | **PR prevents hash collisions** |
| Constructor | Debug comment | Sets `objectCount` and `setStreamMode(true)` | **PR enables event semantics** |

#### SequencerMemoryImpl.java

| Area | Original | PR |
|------|----------|-----|
| Sequence tracking | `ArrayList<SequenceMemory>` with push/pop/peek | Single `childSequenceMemory` field |
| Events buffer | `CircularArrayList<>(FactHandle.class, 100)` fixed | `CircularArrayList<>(Object.class, Math.max(filterCount, 4))` sized to filter count |
| `match()` | Stages a tuple only | Full segment notification: `TupleFactory`, `addInsert`, `notifyRuleLinkSegment`, `forceFlush` |

**Verdict on match():** This is a **critical fix**. The original just staged a tuple — rules would never actually fire from sequencing. The PR properly links segments and forces network evaluation. This was the missing piece for end-to-end rule firing.

#### DynamicFilter.java

| Area | Original | PR |
|------|----------|-----|
| Debug output | `System.out.println("true : " + ...)` | Removed |
| Re-entrancy guard | None | **Epoch-based:** `deliveryEpoch` incremented per assertObject, adapters registered during this delivery are skipped |
| Constraint support | Alpha-only | Alpha + beta (checks `getRequiredDeclarations().length`, does `BetaConstraint` evaluation) |

**Verdict: GENUINE HARDENING + NEW CAPABILITY.** Epoch guard prevents infinite re-entrancy. Beta constraints enable tuple-binding references. However, beta constraint path creates `ContextEntry` via `betaConstraint.createContext()` on every call — object allocation in a hot path.

#### SignalAdapter.java

| Area | Original | PR |
|------|----------|-----|
| `receive()` | Appends to shared event buffer, passes `SignalStatus.MATCHED` | Calls `memory.setData(filterIndex, factHandle)` (slot-indexed), no status parameter |
| New fields | — | `filterIndex`, `registrationEpoch`, `getAnchorTuple()` |

**Verdict: ARCHITECTURAL CHANGE.** Original used shared stream with append. PR uses per-filter-slot storage. New fields serve real purposes (epoch guard, beta constraints).

---

### 2.5 DSL/Model Layer

**The original has NO model/DSL layer for sequencing.** Zero sequencing-specific files in `drools-model/`. The original's `SequenceInRuleTest.java` manually constructs Sequence, LogicGate, Step objects and injects them directly into RuleImpl — bypassing the model layer entirely.

**The PR adds an entirely new model/DSL layer:**

| File | Purpose |
|------|---------|
| `SequenceStep.java` (model) | Marker interface for DSL step composition |
| `SequenceConditionImpl.java` (model) | `Condition.Type.SEQUENCE` model representation |
| `PatternDSL.sequence()` | Entry point: `sequence("name", step1, step2, ...)` with `or()`/`and()` |
| `SequenceScope.java` (compiler) | Scope tracking during rule compilation |
| `KiePackagesBuilder` (+129 lines) | Translates model → runtime Sequence/Sequencer/SequenceNode |
| `LambdaConsequence` (+146 lines) | Supplies sequencer fact-handles to rule consequences |
| 11 PatternDSL test classes | Comprehensive DSL-level tests |

**Verdict: GENUINE NEW CONTRIBUTION.** This bridges PatternDSL to the runtime engine. Without it, sequencing is unusable from rules.

---

## 3. Summary Scorecards

### 3.1 Metal-to-Meta Fidelity

| Pattern | Status |
|---------|--------|
| `long[]` register-indexed gate memory | **Preserved** |
| Bitmask evaluation via `Gates` static methods | **Preserved + bug-fixed** |
| Singleton stateless processors | **Preserved** (private constructors added) |
| Lazy `JobHandle[]` allocation | **Preserved** |
| Linked-list signal adapter chain | **Preserved** |
| CircularArrayList ring buffer | **Improved** (power-of-2 `& mask` instead of `%`) |
| `SignalStatus[]` → `boolean[]` | **Performance improvement** |
| Unrolled switch dispatch | **Removed** (theoretical regression) |
| No-lambda hot path | **Improved** (counter's per-signal lambda gone — but so is the feature) |
| `populateLogicGates()` stream → for-loop | **Improved** |

### 3.2 Capabilities Removed

1. Sub-sequence composition (SequenceStep, stack traversal, push/pop)
2. Loop/repeat (LoopController, count field)
3. Action steps (ActionStep, Consumer-based programmatic steps)
4. Aggregator steps (AggregatorStep, onEnd callback)
5. Composite controllers (CompositeController)
6. ConditionalSignalCounter (count-based gating with LongPredicate)
7. NOR and NAND gate functions
8. DelayFromActivatedTimer
9. DelayFromMatchTimer
10. onStart/onEnd lifecycle callbacks on Sequence

### 3.3 Genuine Improvements

1. DynamicFilter epoch guard (re-entrancy prevention)
2. LogicCircuitStep re-entrancy guard (prevents double-advance)
3. AlphaAdapter next-capture before assertObject (linked-list iteration fix)
4. PhreakSequenceNode full lifecycle (doLeftUpdates, doLeftDeletes, match(), reset())
5. Gates.or() sign bug fix
6. Gates.xor() popcount bug fix
7. VetoSignalProcessor (absence guards)
8. Gate reversion (statusCanRevert, clearInputBit)
9. Beta constraint support in DynamicFilter
10. DSL/model layer (PatternDSL.sequence() through to runtime)
11. CircularArrayList power-of-2 bitmask
12. Sequence.clone() implementation
13. Debug System.out.println removal from hot paths
14. Stream → for-loop in populateLogicGates()

### 3.4 Toni's Superior Designs — Keep These

This section expands on selected items from Section 3.3 that represent architectural design decisions. Items in 3.3 not covered here (bug fixes, debug removal) are still genuine improvements but don't require the same depth of analysis to protect.

These are design decisions in the PR that are demonstrably better than the original. They should be preserved as the foundation for the merged codebase, not rolled back. Each entry explains the original's approach, why the PR's approach is better, and why reverting would be a mistake.

---

**1. SignalStatus elimination → boolean[] with structural separation of concerns**

*Original approach:* A 3-state enum `SignalStatus` (`MATCHED`, `UNMATCHED`, `FAILED`) was threaded through every `consume()` call on the entire signal processing chain. The `SignalProcessor.consume()` signature was `consume(SignalStatus, SequenceMemory, ValueResolver)`. Every signal adapter passed `SignalStatus.MATCHED`. Every `LogicGate.consume()` switched on the status to decide whether to set or clear a bit. The status was stored in a `SignalStatus[]` array in `SequenceMemory`, sized for both gates and counters. This meant every signal dispatch pushed an enum reference onto the method stack, every gate evaluation compared an enum, and every gate's status occupied 4+ bytes (object reference) in the memory array.

*PR approach:* Toni recognised that match propagation, reversion, and failure are three distinct operations with different frequency profiles:
- **Match propagation** (hot — every signal): just set a bit in the gate bitmask. No status parameter needed. The `consume()` signature becomes `consume(SequenceMemory, ValueResolver)` — one fewer parameter pushed per call.
- **Reversion** (rare — only XOR/XNOR gates): separate `clearInputBit()` method. Only called when `statusCanRevert` is true.
- **Failure** (rare — absence guards, timeouts): flows through `VetoSignalProcessor.consume()` → `sequence.restart()`. Structural routing, not a parameter value.

Gate matched state is tracked with `boolean[] gateMatched` — 1 byte per gate vs 4+ bytes for a `SignalStatus` reference. The array is primitive, not a reference array, so no card-marking overhead for GC.

*Why the PR is better:*
- Removes one parameter from every `consume()` call on the entire signal path — fewer bytes pushed to stack per signal
- Eliminates an enum comparison on every gate evaluation (the `switch` on SignalStatus)
- Reduces per-gate memory from 4+ bytes (SignalStatus reference) to 1 byte (boolean)
- Separates three concerns with different performance profiles into three code paths — the hot path (forward signal) is stripped to the minimum
- The UNMATCHED state was used for bit-clearing in the gate, but the PR achieves the same through the explicit `clearInputBit()` path, which is only reached for revertable gates — the common case (AND/OR) never pays for reversion logic

*Why reverting would be a mistake:* Re-introducing `SignalStatus` would add a parameter to every signal dispatch, add an enum comparison to every gate evaluation, and bloat the per-gate memory array — all for carrying information that's `MATCHED` on >99% of calls. The original's design was conceptually uniform (one parameter handles all cases) but operationally wasteful (the common case pays for the rare case).

---

**2. Controller delegation — single dispatch point for all lifecycle**

*Original approach:* State machine lifecycle was split between `Sequence` and `Controller`:
- `Sequence.start()` pushed onto stack, set step=0, activated step[0], called `onStart` callback, THEN called `controller.start()`
- `Sequence.next()` did deactivate/increment/activate, called `onEnd` if complete, THEN called `controller.end()`
- `Sequence.restart()` was a private method — reset step to 0, reset events by offset, re-activated step[0]
- `Sequence.fail()` was a private method — called `step.onFail()` through a failure handler chain

To understand a step transition, you had to read `Sequence.next()` (which does the mechanical deactivate/activate), then follow to `controller.end()` (which decides whether to loop, pop, or complete), then potentially back to `Sequence.restart()` from `LoopController.end()`. The execution path bounced between `Sequence` and `Controller`.

*PR approach:* Toni routes ALL lifecycle through the controller:
- `Sequence.next()` → `controller.next()` (the controller does deactivate/increment/activate AND decides whether to advance or end)
- `Sequence.start()` → `controller.start()` (the controller sets step=0 and activates)
- `Sequence.restart()` → `controller.restart()` (the controller deactivates, clears data, re-starts)

`Sequence` becomes a pure data holder (steps, gates, memory layout). The controller IS the state machine. All transition logic lives in one class.

*Why the PR is better:*
- **Execution path structure (Dimension 15):** You can read the entire lifecycle in one class (the controller). No bouncing between Sequence and Controller to trace a step transition.
- **Extensibility:** When LoopController and CompositeController are restored, each controller fully owns its behaviour. LoopController.end() decides whether to loop or complete — it doesn't share that decision with Sequence.next(). The controller is the single source of truth for "what happens when a step/sequence completes."
- **Testability:** Controllers can be tested in isolation — give them a Sequence and a SequenceMemory, call `next()`, verify the result. No need to mock Sequence's internal methods.
- **Performance:** Same or better. The PR's pattern has the same number of method calls (Sequence.next → controller.next vs Sequence.next doing work then calling controller.end). In some paths it's one fewer call.

*Why reverting would be a mistake:* The original's split-responsibility pattern made the code harder to follow without being faster. The common case (default step advancement) requires reading two classes. With the restored LoopController and CompositeController, the split pattern would become even more confusing — three-way bouncing between Sequence, Controller, and LoopController.

---

**3. TimeoutController extends DefaultController (vs delegation)**

*Original approach:* `TimoutController` (the typo is in the original code) held a `DefaultController` instance as a field and manually forwarded every lifecycle method:
```java
public void start(SequenceMemory memory, ValueResolver vr) {
    defaultController.start(memory, vr);  // forward
    // ... schedule timer
}
public void restart(...) { defaultController.restart(...); /* cancel timer */ }
public void end(...)     { defaultController.end(...); /* cancel timer */ }
```

Three methods that do nothing but forward to `defaultController` and add timer management.

*PR approach:* `TimeoutController extends DefaultController`. Gets `start()`, `next()`, `end()`, `restart()` behaviour automatically. Only overrides the methods where timer management differs.

*Why the PR is better:* Fewer lines, no delegation boilerplate, no risk of forgetting to forward a method when new lifecycle hooks are added. Same runtime cost — the JIT inlines super calls identically to field-delegation calls. The inheritance is appropriate because a timeout controller IS a default controller with timer management added, not a wrapper around an arbitrary controller.

---

**4. Epoch-based re-entrancy guard in DynamicFilter**

*Original approach:* No guard. `DynamicFilter.assertObject()` iterated its linked list of SignalAdapters and called `adapter.receive()` for each. If `receive()` triggered a gate match → step advancement → new adapter registration on the SAME DynamicFilter, the new adapter appeared at the end of the linked list and would receive the same event that triggered its creation. This is a re-entrancy bug that causes:
- The same event to match twice (once on the original adapter, once on the newly registered one)
- Potential infinite recursion if the new adapter's signal also triggers further step advancement

*PR approach:* One `long deliveryEpoch` field on DynamicFilter. Incremented at the start of each `assertObject()`. Each SignalAdapter has a `registrationEpoch` set when it's added. During iteration, adapters whose `registrationEpoch >= startEpoch` are skipped — they were registered during this delivery.

```java
int startEpoch = ++deliveryEpoch;
for (SignalAdapter current = ...) {
    if (current.getRegistrationEpoch() - startEpoch < 0) {  // registered before this delivery
        current.receive(handle, memory, vr);
    }
}
```

*Why the PR is better:*
- **Cost:** One `long` increment per `assertObject()` (~1 cycle), one subtraction + comparison per adapter (~1 cycle). Total overhead for 3 adapters: ~4 cycles. Negligible.
- **Correctness:** Prevents an entire class of re-entrancy bugs that would be nearly impossible to reproduce and debug in production. The epoch pattern is well-known in concurrent systems (used in RCU, epoch-based reclamation) and maps cleanly to the signal delivery problem.
- **No allocation:** The epoch is a primitive field increment. No objects created.

*Why reverting would be a mistake:* The original's re-entrancy bug only manifests under specific step transition patterns (a gate match during assertObject iteration that registers new adapters on the same filter). It's a silent correctness failure — events get double-counted or sequences enter invalid states. The epoch guard costs essentially nothing and prevents it.

---

**5. Per-filter-slot data model (replacing shared event stream)**

*Original approach:* All matched facts were appended to a shared `CircularArrayList<Object>` on `SequencerMemoryImpl`. Sub-sequences managed their region of this shared buffer via position bookmarking:
```java
// On sub-sequence activation:
events.addEmpty(subSequenceMemory.getSequence().getOutputSize());  // reserve slots
subSequenceMemory.setEventsStartPosition(events.size());

// On sub-sequence deactivation:
events.resetHeadByOffset(events.size() - subSequenceMemory.getEventsStartPosition());  // roll back
```

To access "the fact that matched filter 2," you'd compute `events.get(eventsStartPosition + filterOffset)` — arithmetic that depends on knowing the sub-sequence's position in the shared buffer.

*PR approach:* Each `SequenceMemory` has its own `CircularArrayList<Object> data` with direct indexed access:
```java
memory.setData(filterIndex, factHandle);  // store: O(1) indexed write
memory.getData(filterIndex);               // retrieve: O(1) indexed read
memory.clearData();                        // reset: null-fill, no offset math
```

*Why the PR is better:*
- **Simplicity:** No position bookmarking arithmetic. No `addEmpty()` / `resetHeadByOffset()`. No `eventsStartPosition` tracking.
- **Safety:** Sub-sequences have isolated data — they can't corrupt each other's buffer regions.
- **Performance:** Direct indexed access (`data[filterIndex]`) vs offset-based access (`data[startPos + offset]`). Same array operation, but no addition.
- **Consequence access:** A consequence that needs "the fact that matched filter 2" calls `getData(2)` — obvious and O(1). No offset computation.
- **Sub-sequence composition (when restored):** Each sub-sequence's `SequenceMemory` gets its own `CircularArrayList`. No shared buffer management. The sub-sequence stack manages memory lifecycle, not buffer arithmetic.

*Why reverting would be a mistake:* The shared event stream with position bookmarking is strictly more complex, more fragile (arithmetic errors corrupt other sequences' data), and no faster than per-memory indexed access.

---

**6. AlphaAdapter captures `next` before `assertObject()`**

*Original approach:*
```java
for (DynamicFilter f = filters.getFirst(); f != null; f = f.getNext()) {
    f.assertObject(factHandle, reteEvaluator);
}
```
`f.getNext()` is evaluated AFTER `f.assertObject()`. If `assertObject()` triggers step advancement → step deactivation → filter removal from the linked list, then `f`'s `next` pointer has been nulled by the removal. `f.getNext()` returns `null`. The loop terminates. All remaining filters are silently skipped.

*PR approach:*
```java
for (DynamicFilter f = filters.getFirst(); f != null; ) {
    DynamicFilter next = f.getNext();  // capture BEFORE assertObject
    f.assertObject(factHandle, reteEvaluator);
    f = next;
}
```

*Why the PR is better:* One-line fix that prevents silent filter-dropping under step transition. This is a classic linked-list iteration-during-mutation bug. The fix is zero-cost (the `next` read happens anyway — it's just moved earlier).

---

**7. PhreakSequenceNode lifecycle — filling the original's stubs**

*Original state:*
- `doLeftUpdates()`: empty method body `{}`
- `doLeftDeletes()`: stops sequencer, removes from memory, nulls context — but no child tuple cleanup. Comment: `// TODO add code here to propagate deletion of child LT (mdp)`
- `SequenceNodeMemory.reset()`: empty body `{}`
- `doRemove()`: returns `true` unconditionally
- `match()`: creates `new LeftTuple(lt, sink, lt.getPropagationContext(), false)` and adds to staged list — but never triggers segment evaluation. Rules registered on sequencing never fire.
- `hashCode()`: only compares `leftInput.hashCode()` — SequenceNodes with different sequencers on the same left input hash-collide
- Constructor: comment `// Is this still relevant? (mdp for multi input)`, no stream mode

*PR state:*
- `doLeftUpdates()`: full implementation — stops sequencer, deletes child tuples, restarts sequencer, re-adds to memory
- `doLeftDeletes()`: full child deletion with staged/unstaged tuple handling via `deleteChildren()` helper
- `SequenceNodeMemory.reset()`: clears leftTupleMemory, resets stagedChildTuples, clears activeFilters arrays, fills filters with null
- `doRemove()`: checks `isInUse()`, detaches AlphaAdapters from parent ObjectSources
- `match()`: `TupleFactory.createLeftTuple(...)` → `addInsert(trgLeftTuples)` → `notifyRuleLinkSegment(reteEvaluator)` → `forceFlushLeftTuple(...)` → `forceFlushWhenSubnetwork(...)`. Full Phreak segment notification chain.
- `hashCode()`/`equals()`: includes `sequencer.getSequence()` identity — prevents hash collisions
- Constructor: sets `setObjectCount()` and `setStreamMode(true)` — enables event semantics

*Why the PR is better:* Without these implementations, the sequencing engine:
- Cannot fire rules (match() doesn't notify segments)
- Leaks child tuples on delete (no cleanup)
- Silently ignores updates (empty doLeftUpdates)
- Cannot be reset (empty reset())
- Leaks AlphaAdapter connections on removal (no detach)
- Suffers hash collisions (incomplete hashCode)
- Doesn't process events correctly (no stream mode)

This is the difference between a prototype and a production-ready node. Every one of these stubs was a known gap (the original had TODO comments on several). Toni filled them all.

---

**8. Gate reversion (statusCanRevert + clearInputBit)**

*Original approach:* Gates were match-monotonic. Once `gateMemory[gateIndex]` reached `allMatched` and the predicate returned `true`, `gateMatched` was set and the output was consumed. There was no path back. If a gate used `Gates::xor` (exactly one input) and two inputs arrived, the gate would match on the first (one bit set) and stay matched after the second (two bits set) — wrong. XOR with two bits set should UNMATCH.

The original had the UNMATCHED path in its `SignalStatus` switch:
```java
case UNMATCHED: currentMatched = currentMatched & ~(1L << (signalBitIndex - 1)); break;
```
But there was no mechanism to trigger the UNMATCHED path — no caller ever passed `SignalStatus.UNMATCHED` during normal signal processing.

*PR approach:* Toni added two fields to LogicGate:
- `boolean statusCanRevert` — set at construction for XOR/XNOR gates
- `SignalProcessor reversionOutput` — wired to `VetoSignalProcessor` or `LogicGateOutputSignalProcessor.clearParentBit()`

When `statusCanRevert` is true and the gate's `consume()` detects that the predicate transitioned from `true` to `false` (the gate was matched but the new bit-pattern breaks the match), it invokes `reversionOutput.consume()`. This propagates the unmatch through the gate's parent chain.

```java
// In LogicGate.consume():
boolean wasMatched = memory.isLogicGateMatched(gateIndex);
boolean isMatched = predicate.test(currentMatched, allMatched);
if (isMatched && !wasMatched) {
    memory.setLogicGateMatched(gateIndex, true);
    output.consume(memory, vr);  // forward match
} else if (!isMatched && wasMatched && statusCanRevert) {
    memory.setLogicGateMatched(gateIndex, false);
    reversionOutput.consume(memory, vr);  // propagate unmatch
}
```

*Why the PR is better:*
- **Correctness:** XOR/XNOR gates now have correct semantics. The original couldn't express "exactly one of these inputs must match."
- **Zero overhead when not needed:** `statusCanRevert` is `false` for AND/OR gates (the vast majority). The check `wasMatched && statusCanRevert` short-circuits on the first condition for the common case (gate not yet matched). The reversion path is only entered for revertable gates that were previously matched — a rare condition.
- **Architecture fit:** Reversion flows through the same `SignalProcessor` dispatch as forward propagation. No new abstractions, no special-case machinery.

---

**9. VetoSignalProcessor — filling the original's fail() stub**

*Original state:* `Sequencer.fail(SequenceMemory memory)` had an empty body `{}` and a comment `// TODO reset all memory`. `Sequence.fail()` called `step.onFail()` which went through a `StepFailureHandler` chain, but the chain's terminal handler (`FailStackFailureHandler`) just deactivated the step and stopped the sequencer — no restart, no retry, no absence guard semantics.

*PR approach:* `VetoSignalProcessor` is a stateless singleton:
```java
public static final VetoSignalProcessor INSTANCE = new VetoSignalProcessor();

public void consume(SequenceMemory memory, ValueResolver vr) {
    memory.getSequence().restart(memory, vr);
}
```

It's wired as a gate's output for absence patterns. When a "not" gate fires (meaning the vetoed event arrived), the VetoSignalProcessor restarts the sequence from step 0. This enables:
- `sequence(A, not(X), B)` — if X arrives during step 1, restart from step 0
- `sequence(A, nor(X, Y), B)` — if X or Y arrives, restart

*Why the PR is better:*
- Fills a known gap in the original's design (the TODO comment acknowledges it)
- Uses the existing `SignalProcessor` dispatch mechanism — no new object types, no new call paths
- Singleton — zero per-event allocation
- Calls `sequence.restart()` which goes through the controller (the restored controller delegation pattern), so timeout/loop controllers handle the restart correctly

---

**10. CircularArrayList: `& mask` instead of `%`**

*Original approach:* `CircularArrayList` used `index % capacity` for index wrapping. Integer modulo on x86 compiles to `idiv` — 20-40 cycles depending on the CPU microarchitecture. On ARM, integer division is similarly expensive (20-50 cycles).

*PR approach:* Capacity is rounded up to the nearest power of 2. Index wrapping uses `index & mask` where `mask = capacity - 1`. Bitwise AND compiles to a single `and` instruction — 1 cycle on all architectures.

```java
// Construction:
this.windowSize = Integer.highestOneBit(capacity - 1) << 1;  // round up to power of 2
this.mask = windowSize - 1;

// Access:
elements[index & mask]  // vs elements[index % capacity]
```

*Why the PR is better:* 20-40x faster index computation on the data structure that stores every matched fact. The power-of-2 rounding wastes at most `capacity - 1` array slots (bounded, known at construction). This is the original's own design philosophy — hardware-friendly arithmetic — applied to a data structure the original hadn't optimised yet. The fact that Toni applied this pattern shows understanding of the "metal to meta" approach.

---

**11. match() with full Phreak segment notification**

*Original approach:* When a sequence completed, `match()` created a child left tuple and added it to a staged list:
```java
new LeftTuple(lt, sink, lt.getPropagationContext(), false);
// added to stagedList (a TupleList)
```
But it never notified the Phreak segment that new tuples were available. The rule evaluation engine never saw the tuples. Rules registered on sequence completion never fired. The sequencing engine was functionally inert — it processed events, tracked state, completed sequences, but produced no observable output.

*PR approach:*
```java
LeftTuple childLeftTuple = TupleFactory.createLeftTuple(lt, sink, lt.getPropagationContext(), false);
nodeMemory.getStagedChildTuples().addInsert(childLeftTuple);
lt.getMemory().getSegmentMemory().notifyRuleLinkSegment(reteEvaluator);
forceFlushLeftTuple(childLeftTuple, nodeMemory.getStagedChildTuples(), reteEvaluator, ...);
forceFlushWhenSubnetwork(childLeftTuple, ...);
```

*Why the PR is better:* Without this, the sequencing engine literally doesn't work. This is the bridge between the signal processing pipeline and the rule evaluation network. It's the single most important functional contribution in the PR. All the gate bitmask logic, step transitions, and state machine management are infrastructure FOR this moment — when a completed sequence produces a tuple that fires a rule.

---

**12. LogicCircuitStep re-entrancy guard**

*Original approach:* `LogicCircuitStep.activate()` iterated the gate array and called `gate.activate()` on each:
```java
for (LogicGate gate : circuit.getGates()) {
    gate.activate(memory, vr);
}
```
If `gate.activate()` triggers a signal (because a matching fact is already in working memory) → gate matches → step advances → `deactivate()` is called on the SAME step while `activate()` is still iterating — the step has advanced but the loop continues activating gates from the OLD step.

*PR approach:*
```java
int thisStepIndex = memory.getStep();
for (LogicGate gate : circuit.getGates()) {
    gate.activate(memory, vr);
    if (memory.getStep() != thisStepIndex) {
        break;  // step advanced during activation — stop activating old gates
    }
}
```

*Why the PR is better:*
- **Cost:** One `int` capture before the loop (~0 cycles), one `int` comparison per gate (~1 cycle). For a typical 2-3 gate step, that's 2-3 cycles total.
- **Correctness:** Prevents activating gates from a step that's no longer current. Without this, the old step's remaining gates activate alongside the new step's gates — corrupting gate state and potentially triggering spurious matches.

### 3.5 AI-Rewriting Indicators

- VetoSignalProcessor: 50-line Javadoc block with `<h3>` sections, `<pre>` diagrams, `<ol>` lists
- Explaining-the-obvious comments: `// No-op: LogicGateOutputSignalProcessor is a fan-out node whose reset is driven by each downstream LogicGate...`
- `INSTANCE` → `MATCH` rename on TerminatingSignalProcessor (no semantic reason)
- Apache license headers on every file (procedural)
- Javadoc on PropagationTimer interface methods that read like generated documentation

These are cosmetic only — no structural changes exist solely to "look different."

### 3.6 Performance Regressions

1. **LogicGateOutputSignalProcessor** — unrolled switch removed (theoretical, not exercised in practice)
2. **DynamicFilter.test()** — creates `ContextEntry` via `betaConstraint.createContext()` on every call (new path only, not a regression of existing alpha path)

---

## 4. Traceability: Findings → Plan

Every finding in this document maps to a plan phase. Orphaned items (no plan phase) indicate gaps.

### 4.1 Capabilities Removed (Section 3.2) → Plan Phases

| # | Capability | Plan Phase | Status |
|---|-----------|------------|--------|
| 1 | Sub-sequence composition | 3.1, 3.2 | Covered |
| 2 | Loop/repeat | 3.3 | Covered |
| 3 | Action steps | 3.6 | Covered |
| 4 | Aggregator steps | 3.7 | Covered |
| 5 | Composite controllers | 3.4 | Covered |
| 6 | ConditionalSignalCounter | 2.1 | Covered |
| 7 | NOR and NAND gates | 1.3 | Covered |
| 8 | DelayFromActivatedTimer | 2.2 | Covered |
| 9 | DelayFromMatchTimer | 2.2 | Covered |
| 10 | onStart/onEnd callbacks | 3.5 | Covered |

### 4.2 Genuine Improvements (Section 3.3) → Plan Action

| # | Improvement | Action | Plan Phase |
|---|-----------|--------|------------|
| 1 | Epoch guard | KEEP (PR superior design) | — |
| 2 | LogicCircuitStep re-entrancy guard | KEEP | — |
| 3 | AlphaAdapter next-capture | KEEP | — |
| 4 | PhreakSequenceNode lifecycle | KEEP | — |
| 5 | Gates.or() fix | KEEP | — |
| 6 | Gates.xor() fix | KEEP | — |
| 7 | VetoSignalProcessor | KEEP | — |
| 8 | Gate reversion | KEEP | — |
| 9 | Beta constraint support | KEEP + fix (caches ContextEntry) | 1.2 |
| 10 | DSL/model layer | KEEP + extend | 4.6 |
| 11 | CircularArrayList bitmask | KEEP | — |
| 12 | Sequence.clone() | KEEP | — |
| 13 | Debug println removal | KEEP | — |
| 14 | Stream → for-loop | KEEP | — |

### 4.3 Superior Designs (Section 3.4) → Plan Action

| # | Design | Action |
|---|--------|--------|
| 1 | SignalStatus → boolean[] | KEEP (plan extends to matchedMask in 2.3) |
| 2 | Controller delegation | KEEP |
| 3 | TimeoutController extends DefaultController | KEEP |
| 4 | Epoch guard | KEEP |
| 5 | Per-filter-slot data model | KEEP |
| 6 | AlphaAdapter next-capture | KEEP |
| 7 | PhreakSequenceNode lifecycle | KEEP |
| 8 | Gate reversion | KEEP |
| 9 | VetoSignalProcessor | KEEP |
| 10 | CircularArrayList & mask | KEEP |
| 11 | match() segment notification | KEEP |
| 12 | LogicCircuitStep re-entrancy guard | KEEP |

### 4.4 Performance Regressions (Section 3.6) → Plan Phases

| # | Regression | Plan Phase | Status |
|---|-----------|------------|--------|
| 1 | Unrolled switch removed | 1.1 | Covered |
| 2 | ContextEntry allocation | 1.2 | Covered |
