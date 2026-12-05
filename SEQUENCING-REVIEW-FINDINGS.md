# Sequencing Engine Review — Findings

## Summary

### 1. Verdict

**Ready after the listed fixes. Not ready as written.**

An implementer who follows the four documents chunk by chunk would not end up with correct code. Six of the Plan's designs fail when traced against the PR code: the loop controller, the composite controller, the sub-sequence stack, sub-sequence data, the delay timers and bitmask adapter dispatch. Three more sketches would break working behaviour if copied (Plan 1.2, 1.3, 6.8). Corrected designs for all of them are in this file and keep to P1-P15, so no further architectural work is needed, but the Plan sections have to be rewritten from them before implementation starts. The chunks not named in the table below are followable once the Breakdown is regenerated.

Four choices inside the corrected designs were put to the document owner:

- **Decided:** a deadline on a looping sequence covers the whole loop, not one pass (DES-3, DOC-7).
- **Decided:** the 64 limit on `matchedMask` applies per step, not per sequence (DES-8).
- **Decided:** aggregation is the hybrid: slots for the consequence, plus an opt-in per-sequence event history and a reserved output slot (ACC-1 fix 3, DES-6).
- **Decided, then revised:** every failure site goes through `Sequence.fail()` (DOC-10 item 1). The first decision also dropped the `StepFailureHandler` interface. That part is reversed: the handler is restored as an extension point, `Sequence.fail()` hands the failure to the current step's handler, and the default handler stops the whole stack (Plan 3.8, 3.9).
- **After this review, lifecycle:** Plan 3.1 to 3.9 were checked from first principles, on a state model of a sequence and its sub-sequence stack. The stack, the exits and the timer epochs hold: no adapter, job or stack entry is left by any exit. Seven corrections follow (DES-29 to DES-35) and are applied to the Plan and the Breakdown.
- **After this review, DSL:** Plan 4.6 was checked from first principles: what each form must mean, what a rule author can write, and what the engine can execute. The translation of the forms to engine objects holds. Nine corrections follow (DES-36 to DES-44) and are applied to the Plan and the Breakdown: two rejection paths that could not be reached or were missing, one form accepted that never completes, and three capabilities the engine has that the DSL had closed (`SequenceContext.get`, a deadline on a child sequence, `absent(count(...))`).
- **After this review, aggregation:** Plan 3.7 was checked from first principles, with 4.5 and the aggregate parts of 4.6. The history, the output slot and the timing of `onEnd` hold; seven corrections follow (DES-22 to DES-28) and are applied to the Plan and the Breakdown.
- **After this review, circuit builder:** Plan 7.2 was checked from first principles. Its shape and numbering hold, and the numbering was confirmed against the model compiler's code; four corrections follow (DES-18 to DES-21).
- **After this review, timers:** Plan 2.2 was checked again from first principles. The `DelayFromActivatedTimer` semantics hold; three corrections follow from the check (DES-15, DES-16, DES-17) and are applied to the Plan and the Breakdown.
- **After this review, timers, second read:** the corrected Plan 2.2 was traced independently for all three timers, on the Plan's sketches and the fix commit's code. The hold rule of DES-15 and rule C6 hold. Five corrections follow (DES-45 to DES-49) and are applied to the Plan and the Breakdown: a timer action now acts only for its gate's current job, and with that rule C3 is withdrawn, so a `TimeoutTimer` may be on any gate, as in the original.
- **After this review:** the documents were checked chunk by chunk against the code and corrected. The two optional index designs (Plan 6.13 Tier 2 and Tier 4, findings PERF-5 and PERF-4) are deferred as future work and have no chunk; references below to Breakdown 6.13b or 6.13c describe the documents as reviewed.
- **After this review, event delivery:** a suspected defect was confirmed with a test: one event can advance one left tuple by two steps (BUG-10). It is fixed on the PR by a second fix commit, with four regression tests. The redesigned delivery of Plan 6.1 and 6.13 Tier 1 would have reintroduced it (DES-50); Plan 1.6, 4.3, 6.1, 6.13 Tier 1, 6.15 and 6.21 and their chunks are corrected, and Plan 1.6 now states the invariant: one event advances one left tuple by at most one step.
- **After this review, whole read:** the corrected Plan, Breakdown and Instructions were read together for places where the corrections disagree with each other or with text they did not touch. Signatures, rule numbers, chunk order and counts agree; twelve corrections follow (DES-51), one of them a gate that chunk 3.7a could not meet as worded.
- **After this review, open checks:** the items that earlier checks had listed as not verified were settled by reading the code end to end: the consequence path of an aggregate's result, the consumers of a view item's variables, the callback types, session marshalling, the original tests to be ported, the benchmark stub, the lifecycle exits against the timer job handle, and the callers of every changed signature. The designs hold. Seven corrections follow (DES-52 to DES-58) and are applied to the Plan and the Breakdown: three test ports and three benchmarks that could not be made as written, one edit site missing from the consequence path, and a new Plan section, 3.10, stating that sequence state is not marshalled. One question is left open: what a parent gate's reset of a timed input gate means for that gate's pending job.
- **After this review, decisions:** eight decisions made during the corrections were each tested from first principles: traced through concrete scenarios on the Plan's sketches and the code, and compared with the alternatives and with the original. All eight outcomes hold. Eight corrections follow (DES-59 to DES-66) and are applied to the Plan, the Breakdown and the Instructions: `onStart` runs once per attempt; `SequenceContext.get` is stated exactly; veto inputs are not recorded; an output counter on a revertable gate is allowed only on a tree root (rule C7); a `DelayFromMatchTimer` never fails a sequence, which also settles the question left open above; the failure cause is an enum and the handler is given the source of the failure and a way to its parent; a `TimeoutTimer` on a gate that matches at activation is rejected (rule C8); and the DSL shows the pass number, `getPass()`, in place of the engine's count.
- **After this review, nested delivery and defined behaviour:** the eight items that earlier checks had left open were each settled by a test or by reading the code. One was a defect: a delivery that begins inside another delivery to the same node lost events, advanced a tuple twice or delivered to an adapter that had left its filter (BUG-11). It is fixed on the PR by a third fix commit, with six regression tests and twelve `defined_*` tests that pin behaviour which is defined and not a defect; the suite is 299 tests run (219 and 80, 1 skipped). Bringing the documents into line with a first form of that commit found one further defect in it by trace, without consequence until a gate counts its inputs (BUG-12). It was then reproduced by a test and fixed in the same commit, by a walk that records nothing on an adapter; the same change took the per-adapter cost of nested delivery off the adapters that are not disturbed. Three corrections to the Plan follow: the delivery design at every section that touches it, with the rules for the adapter array and the mask walk under nested delivery (DES-67); a check after every call to caller code that can stop a sequence (DES-68); and the eight behaviours stated as defined (DES-69).
- **After this review, second whole read:** three sets of edits, made one topic at a time (failure handling, open checks, event delivery), were read against each other and against the committed code. Ten contradictions were corrected in place (DES-70): the second `bug12_*` test and the counts that depend on it, the one existing DSL test that rule C8 now rejects and where the DSL form is refused, the rule list of chunk 7.2 and the missing C2 case of 7.10, a missing dependency of 2.1b, the retired chain that chunk 6.1 must delete, and the benchmark stub of 6.21.
- **After this review, rule C8:** rule C8 was checked against the code and the one existing test that builds the form it rejects. The engine behaviour it closed is defined: a `TimeoutTimer` on a gate that is true at activation advances the step at once. The defect is in the DSL: `within(d, noneOrAll(a, b))` is not folded into the next step, so the timeout never fires and the guard is not applied, and the existing test would pass without the step. One correction follows (DES-71) and is applied to the Plan and the Breakdown: C8 is withdrawn from the circuit builder and `ViewPatternBuilder` rejects the form.

### 2. CRITICAL findings

| ID | Finding | Chunks blocked |
|---|---|---|
| ACC-1 | The ordered event stream and sub-sequence output slot that aggregation depends on are not listed as removed, and have no design | 3.7, 4.5, 4.6a |
| ACC-2 | Counters on gate outputs are not recorded, and the Plan's counter cannot be one | 2.1b, 2.1c, 4.6c |
| ACC-3 | The original's `nor` is never true and its `nand` computes NOR; the Plan restores both verbatim | 1.3 |
| DES-1 | `LoopController` never loops: `next()` ends inside `DefaultController` | 3.3b, 3.3c, 4.6b |
| DES-2 | `LoopController.restart()` reads past the step array; the count is reset on every pass; the predicate is tested in the wrong order | 3.3a, 3.3b |
| DES-3 | `CompositeController.end()` is never reached | 3.4 |
| DES-4 | `TimeoutController` as a modifier activates step 0 twice, which throws, and calls `match()` | 3.4 |
| DES-5 | The stack has no root, is popped twice per completion, and is not unwound on restart, fail or stop; rules fire early and adapters leak | 3.1a, 3.1b, 3.2, 3.2b, 4.1, 4.3 |
| DES-7 | Sub-sequence data allocates per activation, aliases slots, and is invisible to the consequence | 3.2, 4.5, 4.6a |
| DES-8 | `matchedMask`: "reset" as written clears every gate, and the 64 bound is not enforced | 2.3a, 2.3b |
| DES-9 | Both delay timers hold a match and never release it | 2.2a, 2.2b, 2.2c |
| DES-12 | Bitmask adapter dispatch assumes at most 64 adapters per filter; a filter has one per left tuple | 6.1a, 6.1b, 6.13a |
| DES-13 | The restructured `LogicGate.consume()` drops reversion, the timer and `resetPrior` | 6.8 |
| DOC-1 | The Plan 1.2 sketch calls `isAllowedCachedRight`, which evaluates the wrong side and throws for combined constraints | 1.2 |
| BUG-2 | A timer action queued before a match or restart fails the sequence afterwards (PR code; Plan 2.2 builds on the same check) | 2.2a, 2.2b, 2.2c |

### 3. Order in which to apply the document fixes

1. **Comparison:** ACC-1 to ACC-15. The other documents cite it, so its facts go first.
2. **Instructions:** DOC-8 (the `Instructions` fields), DOC-9 (gates), DOC-10 (conflicts with the Plan), PERF-3 (P9).
3. **Plan, start of work and Phase 1:** new chunks 0.1 and 0.2 (DOC-6); 1.1 (ACC-11); 1.2 (DOC-1, ACC-10); 1.3 (ACC-3); 1.4 (DOC-9); the timer-epoch fix (BUG-2); the filter bitmask moved forward (BUG-1).
4. **Plan Phase 6a:** 6.5 (DOC-4), 6.6 (DES-10), 6.8 (DES-13), 6.1 (DES-12), 6.11 (DES-14), and the gate opcode switch (PERF-1).
5. **Plan Phase 2:** 2.1 (ACC-2, DES-11), 2.3 (DES-8), 2.2 (DES-9, BUG-6), leaf-gate removal (PERF-2).
6. **Plan Phase 3:** replace 3.1 to 3.5 with the corrected controller and stack design (DES-1 to DES-7); 3.7 (ACC-1); 3.8 and 3.9 (DOC-3, DOC-10); BUG-3, BUG-4 and BUG-7 fall out of the same design.
7. **Plan Phases 4, 5, 6b:** 4.2 (DES-11), 4.5 and 4.6 (DES-7, DOC-11, DOC-13), 5.1 and 5.2 (DOC-13), 6.13 (PERF-4, PERF-5).
8. **Breakdown:** regenerate from the corrected Plan, then apply DOC-2, DOC-3, DOC-5 (chunk merges), DOC-11 (orphans), DOC-12 (dependencies), and rebuild the Parallelism Map.

### 4. Verification

Everything the first pass of this review left unverified has now been run or traced. The PR code was built from source (`mvn -pl drools-test-coverage/test-compiler-integration,drools-model/drools-model-compiler -am`), and tests and benchmarks were run against that build on Corretto 22.0.2, arm64.

Files added for this (none of the four documents and no main source was changed):

- `drools-test-coverage/test-compiler-integration/src/test/java/org/drools/mvel/integrationtests/phreak/sequencing/SequencingReviewReproducerTest.java` — seven tests, each asserting correct behaviour, each failing on the PR code.
- `drools-test-coverage/test-compiler-integration/src/test/java/org/drools/mvel/integrationtests/phreak/sequencing/SequencingReviewSessionResetTest.java` — two tests for BUG-8; one passes, one fails.
- `drools-model/drools-model-compiler/src/test/java/org/drools/modelcompiler/SequencingReviewPathFlushTest.java` — four tests for BUG-9; all pass.
- `sequencing-review-bench/` — JMH benchmarks (`run.sh` compiles and runs them against the module output).

The failing tests are left failing on purpose: they are the regression tests for the fixes. They must not be merged before the fixes, or they will break the build.

**Bugs**

| Finding | Result | Evidence |
|---|---|---|
| BUG-1 | Reproduced | `bug1_eventReachesFilterListedAfterAnEmptiedFilter`: expected step 3, was 2. The tuple waiting on the last filter never sees the event |
| BUG-2 (step timeout) | Reproduced | `bug2_staleStepTimeoutActionDoesNotFailAnAdvancedSequence`: expected step 1, was 2 (failed) |
| BUG-2 (deadline) | Reproduced | `bug2_staleDeadlineActionDoesNotFailARestartedSequence`: expected step 0, was 2 (failed) |
| BUG-3 | Reproduced | `bug3_deletingTheLeftTupleCancelsTheDeadline`: a live job remains 10,000 ms out after the tuple is deleted |
| BUG-4 | Reproduced | `bug4_leftTupleUpdateClearsMatchedFacts`: slot 0 still holds the fact of the abandoned run |
| BUG-5 | **Withdrawn** | Not reachable. A gate that is true at activation and returns the sequence to the same step is true again on the nested activation, so the recursion never returns to the guard (that is BUG-7); every bounded case leaves a different step index, which the guard sees |
| BUG-7 (empty) | Reproduced | `bug7_emptySequenceIsRejectedBeforeItStarts`: `ArrayIndexOutOfBoundsException` at session start |
| BUG-7 (self-triggering) | Reproduced on the engine API | `bug7_selfTriggeringStepIsRejectedBeforeItStarts`: `StackOverflowError`. The DSL already rejects such steps (`ViewPatternBuilder.java`, `hasPositiveTrigger`); the engine API does not |
| BUG-8 | Reproduced, narrower than stated | Session reset clears the timer service, so scheduled jobs do not survive (`bug8_sessionResetDropsScheduledJobs` passes). An action already queued when the reset runs throws `NullPointerException` at `LinkedList.java:177` (`bug8_deadlineActionQueuedBeforeAResetIsHarmless` fails) |
| BUG-9 | **Withdrawn** | Not a defect. Four tests with a subnetwork after the sequence, three rules over the same patterns, and two anchors all fire correctly |
| BUG-10 | Reproduced, after the review | `bug10_oneEventAdvancesATupleByOneStepOnly`, `bug10_betaConstrainedStepDoesNotDoubleAdvance`, `bug10_eventMatchingTwoObjectTypesAdvancesOneStepOnly`: expected step 1, was 2. Run on the fix commit, before the second fix commit |
| BUG-11 | Reproduced, after the review | The six `bug11_*` tests, run on the second fix commit, before the third: five fail on a step index (`...StaysLinkedForTheOuterDelivery` expected 3 but was 2; `...RegisteredAfterANestedDeliveryDoesNotReceiveTheOuterEvent` expected 2 but was 1; `...OfAnotherObjectTypeDoesNotReceiveTheOuterEvent` expected 1 but was 2; `...RegisteredByANestedDeliveryDoesNotReceiveTheOuterEvent` expected 3 but was 2; `...RemovedByANestedDeliveryDoesNotReceiveTheOuterEvent` expected 1 but was 2) and `bug11_adapterRemovedByATimeoutInsideADeliveryDoesNotReceiveTheEvent` throws `ArrayIndexOutOfBoundsException: Index 2 out of bounds for length 2` |
| BUG-12 | Traced, then reproduced | `bug12_adapterReachedByANestedEventReceivesTheOuterEventOnce`, run on the first form of the third fix commit: expected 2 but was 3 (the first tuple's gate received the outer event twice) |

**Performance** (JMH 1.37, 2 forks, 5 iterations of 1 s after 3 warm-up iterations; average time, lower is better)

| Finding | Measured | Result |
|---|---|---|
| PERF-1 | Gate evaluation with 1 / 2 / 4 predicate classes at the site: 2.24 / 2.83 / 4.52 ns. Opcode switch with 4 gate types: 2.24 ns. `-XX:+PrintInlining` with 4 classes: `LongBiPredicate::test ... failed to inline: virtual call` | Confirmed. The shared site doubles the gate cost once four gate types are in use; the switch removes all of it |
| PERF-2 | Per signal for `and(A, B)`: 8.31 ns with a leaf gate per pattern, 2.98 ns with the patterns as direct inputs | Confirmed. 2.8 times the gate cost |
| PERF-3 | `java -XX:+PrintFlagsFinal`: `MaxInlineLevel = 15`, `FreqInlineSize = 325`, `TypeProfileWidth = 2` | Confirmed |
| PERF-4 | One event against 1 / 100 / 10,000 waiting tuples: linear 5.5 / 189 / 76,462 ns; keyed table 5.0 / 6.2 / 19.8 ns | Confirmed. 3,900 times at 10,000 tuples |
| PERF-6 | Traced, not measured | **Fix withdrawn.** The flush itself allocates a cursor and a tuple set per node, so reusing one object gains nothing |
| PERF-7, ACC-11 | One-target output dispatch: PR 6.03, switch as in Plan 1.1 6.11, one-target call first 6.16 ns (error ±0.15 to ±0.25) | No measurable difference. ACC-11 stands as a wording error (the Plan's stated gain does not exist); the cost it predicted does not exist either. **PERF-7 withdrawn** |
| PERF-8 | Activate and deactivate a two-adapter step: PR 8.8 to 9.6 ns, adapter holding its filter 5.5 to 5.8 ns | Confirmed, about 3.5 ns per transition. The PR figure is a lower bound: the benchmark's memory stub is cheaper than `SequencerMemoryImpl` |
| DES-10 | `-XX:+PrintInlining`: `SequenceMemory::getLogicGateMemory (5 bytes) accessor`, `isLogicGateMatched ... inline (hot)` | Confirmed. The getters are inlined; Plan 6.6 would save nothing |

These are micro-benchmarks of the gate and filter paths in isolation, with stub memories and a counting sink. They size each effect relative to its alternative; they are not end-to-end throughput figures.

**Source reading**

- `LambdaConsequence.java` is now read in full. `KiePackagesBuilder.java` is read at every sequencing-related line (395-448 and 540-551 in addition to 552-853). `PatternDSL.java` is read at every sequencing-related declaration (1783-1820, 1937-2030). `ViewPatternBuilder.java` 176-470, `SequenceBuilder.java` and `SequenceScope.java` are read in full.
- The 215 tests of the eleven `PatternDSLSequence*Test` classes and the 26 tests of the PR's five `PhreakSequencer*Test` classes were run and pass. Their method names were all read; the five that cover the same ground as BUG-2, BUG-4 and BUG-8 were read in full. None of them exercises the cases reproduced above: they drive timers with the pseudo clock, where a cancelled job never queues an action, and they restart through a veto, which does clear the slots.
- Not read line by line: the remaining bodies of the DSL test classes, and the non-sequencing parts of `KiePackagesBuilder.java` and `PatternDSL.java`. No finding depends on them.

**Not done**

- No end-to-end throughput benchmark exists yet (Plan 5.5). The figures above do not replace it.
- The session-start setup check wanted to add a project type, workspace and issue tracking to `CLAUDE.md`. It was skipped; it is outside this review.

---

Reviewed: `SEQUENCING-COMPARISON.md` (Comparison), `SEQUENCING-RESTORATION-PLAN.md` (Plan), `SEQUENCING-INSTRUCTIONS.md` (Instructions), `SEQUENCING-WORK-BREAKDOWN.md` (Breakdown).

Code read: the original (`https://github.com/mdproctor/drools`, branch `sequentiallogic`, `5fd8820e67c`) and the PR's source as it is on the documents branch (`wip/sequencing-analysis`, `b6f2e90b9da` at the time of the review). Both commits were confirmed before reading.

Conventions used below:

- "orig" and "PR" prefix file references. Paths are shortened: `Sequence.java`, `LogicGate.java` and the other engine classes are under `drools-base/src/main/java/org/drools/base/reteoo/` (and its `sequencing/` subpackages); `SequenceNode.java` and `SequencerMemoryImpl.java` are under `drools-core/src/main/java/org/drools/core/reteoo/`.
- Every line number was read in this session. Where a file was read without line numbers, the method is named instead.
- The first pass was static. The verification pass (Summary section 4) built the PR and ran tests and benchmarks; findings changed by it say so in their Evidence line.

Readings chosen where the documents were ambiguous:

- A whole-sequence deadline combined with a loop is read as covering the whole loop, not one iteration (Plan 7.3 calls `.within()` a "whole-sequence timeout").
- "Capability" in Comparison 3.2 is read as behaviour that the original's main source implements, whether or not a test exercises it.

---

## Objective 1: Are the documents accurate about the code?

### Checklist

**Comparison 3.2 — capabilities removed (10)**

| # | Item | Verdict | Evidence |
|---|---|---|---|
| 3.2-1 | Sub-sequence composition | Accurate | orig `SequenceStep.java:21-41`, `Sequencer.java:22-31,41-59`, `SequencerMemoryImpl.java:31,70-97`. PR `Sequencer.java:38-41` adds the root only; PR `SequencerMemory.java:27-47` has no stack methods. |
| 3.2-2 | Loop/repeat | Accurate | orig `Sequence.java:232-257` (`LoopController`), `452,559-565` (`count`). Neither exists in PR `Sequence.java`. |
| 3.2-3 | Action steps | Accurate | orig `ActionStep.java:9-26`. PR `Step.java:26-49` creates `LogicCircuitStep` only. |
| 3.2-4 | Aggregator steps | Incomplete | orig `AggregatorStep.java:8-13` exists and is absent from the PR. The item omits what the step depends on: see ACC-1. |
| 3.2-5 | Composite controllers | Accurate | orig `Sequence.java:299-326`. Absent from the PR. Note for the Plan: the original forwards `start`/`restart`/`end` to every controller with no primary; no original test uses it. |
| 3.2-6 | ConditionalSignalCounter | Incomplete | orig `ConditionalSignalCounter.java:10-108`; absent from the PR. The item does not record that counters sit on gate outputs as well as inputs: see ACC-2. |
| 3.2-7 | NOR and NAND | Incomplete | orig `Gates.java:9,11`; absent from PR `Gates.java:21-36`. Neither original function computes what its name says: see ACC-3. |
| 3.2-8 | DelayFromActivatedTimer | Incomplete | orig `LogicGate.java:231-257` exists; absent from the PR. In the original it never propagates a match: see ACC-4. |
| 3.2-9 | DelayFromMatchTimer | Accurate | orig `LogicGate.java:259-286`, action at `387-397`. Absent from the PR. |
| 3.2-10 | onStart/onEnd callbacks | Accurate | orig `Sequence.java:44-45,172-174,193-195`. Absent from the PR. |

**Comparison 3.3 — improvements (14)**

| # | Item | Verdict | Evidence |
|---|---|---|---|
| 3.3-1 | DynamicFilter epoch guard | Inaccurate | The guard exists (PR `DynamicFilter.java:33,45-48,61,66-68`) and is needed. The description of the original's failure is wrong: see ACC-6. |
| 3.3-2 | LogicCircuitStep guard | Inaccurate | Guard at PR `LogicCircuitStep.java:40-46`. The reasoning about the original is wrong: see ACC-7. |
| 3.3-3 | AlphaAdapter next-capture | Incomplete | Bug confirmed in orig `SequenceNode.java:361`; fix at PR `SequenceNode.java:347-351`. The fix covers removal of the current filter only: see ACC-5. |
| 3.3-4 | PhreakSequenceNode lifecycle | Accurate | orig `SequenceNode.java:297,329-332,469,475-490`; PR `SequenceNode.java:267-276,307-320,474-529`; PR `SequencerMemoryImpl.java:123-141`. |
| 3.3-5 | `Gates.or` sign fix | Accurate | orig `Gates.java:6` `(a & b) > 0` is false when bit 63 is set in both; PR `Gates.java:24` uses `!= 0`. Reachable only with a 64-input gate. |
| 3.3-6 | `Gates.xor` fix | Accurate | orig `Gates.java:13-16`: for `v > 0`, `v & -v` is the lowest set bit, never 0, so the function always returns false. PR `Gates.java:26-29` tests for a single bit. |
| 3.3-7 | VetoSignalProcessor | Accurate | PR `VetoSignalProcessor.java:74-99`. orig `Sequencer.java:61-64` is an empty `fail`. |
| 3.3-8 | Gate reversion | Accurate | PR `LogicGate.java:35,47,124-138,141-157`. See ACC-9 for the 3.4 write-up. |
| 3.3-9 | Beta constraint support | Accurate | PR `DynamicFilter.java:63,75-84,88-96`. |
| 3.3-10 | DSL/model layer | Accurate | PR has `SequenceConditionImpl`, `SequenceScope`, the model `SequenceStep` and 11 `PatternDSLSequence*Test` classes; the original's `drools-model` has no sequencing class. |
| 3.3-11 | CircularArrayList bitmask | Accurate | orig `CircularArrayList.java:27,32,41,45,49,57` use `%`; PR `CircularArrayList.java:40-43,49,60` use `& mask`. |
| 3.3-12 | `Sequence.clone()` | Accurate | orig `Sequence.java:143-145` returns null; PR `Sequence.java:118-125`. |
| 3.3-13 | println removal | Accurate | orig `DynamicFilter.java:42`, `SequenceNode.java:355`, `LogicGate.java:216,279,300`, `Sequence.java:275,341`. None in the PR files read. |
| 3.3-14 | Stream to for-loop | Accurate | orig `Sequence.java:95`; PR `Sequence.java:77-88`. |

**Comparison 3.4 — superior PR designs (12)**

| # | Item | Verdict | Evidence |
|---|---|---|---|
| 3.4-1 | SignalStatus to `boolean[]` | Accurate | orig `SignalProcessor.java:8-10`, `LogicGate.java:103-121`, `Sequence.java:468,481`; PR `SignalProcessor.java:26-28`, `Sequence.java:243,262,273-279`. |
| 3.4-2 | Controller delegation | Incomplete | Both sides are described correctly (orig `Sequence.java:167-198`; PR `Sequence.java:151-157,173-175,196-217`). "Sequence becomes a pure data holder" is not true: see ACC-14. |
| 3.4-3 | TimeoutController extends DefaultController | Accurate | orig `Sequence.java:259-297`; PR `Sequence.java:403-437`. The reasoning ("IS a default controller") conflicts with Plan 3.4, which uses it as a modifier: see DES-4. |
| 3.4-4 | Epoch guard | Inaccurate | Same finding as 3.3-1: ACC-6. |
| 3.4-5 | Per-filter-slot data | Inaccurate | See ACC-1 and ACC-8. |
| 3.4-6 | AlphaAdapter next-capture | Incomplete | Same finding as 3.3-3: ACC-5. |
| 3.4-7 | PhreakSequenceNode lifecycle | Accurate | As 3.3-4. Each of the seven "original state" bullets was confirmed, including the comment at orig `SequenceNode.java:82`. |
| 3.4-8 | Gate reversion | Inaccurate | See ACC-9. |
| 3.4-9 | VetoSignalProcessor | Accurate | orig `Sequencer.java:61-64`, `AbstractStep.java:36-50`; PR `VetoSignalProcessor.java:84-87`. Snippet differences: ACC-12. |
| 3.4-10 | CircularArrayList `& mask` | Incomplete | The change is as described; the snippet and the size of the gain are not: ACC-12. |
| 3.4-11 | `match()` segment notification | Incomplete | orig `SequencerMemoryImpl.java:128-131`; PR `SequencerMemoryImpl.java:123-141`. The quoted PR code is not the PR's code: ACC-12. |
| 3.4-12 | LogicCircuitStep guard | Inaccurate | Same finding as 3.3-2: ACC-7. |

**Comparison 3.6 — performance regressions (2)**

| # | Item | Verdict | Evidence |
|---|---|---|---|
| 3.6-1 | Unrolled switch removed | Accurate | orig `LogicGateOutputSignalProcessor.java:19-55`; PR `LogicGateOutputSignalProcessor.java:25-36`. Every construction passes one `SignalIndex` (PR `KiePackagesBuilder.java:807`). The Plan's claimed gain is wrong: ACC-11. |
| 3.6-2 | ContextEntry per call | Incomplete | PR `DynamicFilter.java:91`. A second allocation on the same path is missed: ACC-10. |

### Findings

#### ACC-1 — The Comparison does not list the ordered event stream and sub-sequence output slot as a removed capability

- **Severity:** CRITICAL
- **Location:** Comparison 3.2 (missing item), 3.4 item 5, 2.2 table rows "Events" and "`outputSize`"; Plan 3.1, 3.2, 3.7, 4.5
- **Problem:** The original appends every matched fact, in arrival order, to one stream (orig `SignalAdapter.java:22`). A sub-sequence reserves `outputSize` slots in the parent's stream before it starts and records where its own events begin (orig `SequenceStep.java:25-29`); on deactivation the head rolls back so the parent keeps only the reserved slot (orig `SequenceStep.java:37-39`). `AggregatorStep` depends on all three. The original's aggregator test reads every event of each loop iteration from `eventsStartPosition` to `size()` and writes the result into the reserved slot (orig `PhreakSequencerAggregatorTest.java`, the `aggregator` lambda in `setup()`), and then asserts that the parent stream holds `[b0, recorder, b7]`.

  The PR's slot model keeps one fact per filter (PR `Sequence.java:305-307`, `CircularArrayList.java:59-64`). A filter that matches twice overwrites its slot, there is no arrival order, and there is nowhere to put a sub-sequence's result. The Comparison's 2.2 table records `eventsStartPosition` and `outputSize` as removed, but 3.2 does not list them, 3.4 item 5 calls the slot model "strictly" simpler and no slower, and the traceability table has no row. Plan 3.7 restores `AggregatorStep` as a constructor that sets `onEnd`, which leaves the callback nothing to aggregate over and nowhere to store the result.
- **Evidence:** Confirmed (code and test read in both repos).
- **Fix:**
  1. Add Comparison 3.2 item 11: "Sub-sequence output slot and per-iteration event access (`outputSize`, `eventsStartPosition`, `addEmpty`, `resetHeadByOffset`)", and a row in 4.1 pointing to Plan 3.7.
  2. In Comparison 3.4 item 5, replace "strictly more complex, more fragile ... and no faster" with: "The slot model gives the consequence O(1) access by filter index and removes the bookmarking arithmetic. It keeps one fact per filter, so it does not by itself provide the event history or output slot that aggregation used; Plan 3.7 supplies those."
  3. Give Plan 3.7 a design. Decided: the hybrid. Slots stay as they are for the consequence (P14); a sequence that asks for it also records every event of the current pass, in arrival order.
     - *Opt-in at build time.* `Sequence` gets `final boolean recordsEvents` and `final int outputSlot` (a slot index reserved by the builder, or -1). `AggregatorStep` sets both on its child sequence. A sequence that does not record pays one branch per signal and nothing else.
     - *Storage.* `SequenceMemory` gets `Object[] history` and `int historySize`, null until the first recorded event (P5). It belongs to the recording sequence's own memory, so a child's events never enter the parent's history; the parent sees only the output slot, as in the original.
     - *Write.* `SignalAdapter` gets `final boolean records`, copied from its sequence. `receive()` becomes `memory.setData(filterIndex, handle); if (records) memory.record(handle); output.consume(...)`. The append happens before any counter, so `atLeast(3)` leaves three events in the history. `record` grows the array by doubling only when a pass exceeds every earlier pass; that is the one permitted allocation, and the chunk 0.2 test warms to the peak first.
     - *Read.* `onEnd` fires at the end of every pass, before data is cleared (DES-6). The callback reads `history[0 .. historySize)` and the slots, and stores or updates its result at `outputSlot`.
     - *Clear.* `clearData()` also nulls `history[0 .. historySize)` and sets `historySize = 0`, so each pass starts empty and no fact is retained.
     - *Consequence.* The consequence casts a slot to `FactHandle` (PR `LambdaConsequence.java:133,412`). An output slot holds the aggregator's own object, so chunk 4.6e must bind an aggregator variable to the slot's object directly.
     - *Test.* The original's `PhreakSequencerAggregatorTest` ports almost unchanged: the recorder holds `b1, b2`, then `b1..b4`, then `b1..b6`.
     - *Chunks.* Split 3.7 into 3.7a (history and output slot on `Sequence`, `SequenceMemory`, `SignalAdapter`; gates G1, G2, G3, G6, G7) and 3.7b (`AggregatorStep` and the ported test). The branch in `receive()` is on the signal path: measure it with the Plan 5.5 signal-throughput benchmark on a non-recording sequence.

#### ACC-2 — Output-side counters are not recorded, and the Plan's counter cannot be used as one

- **Severity:** CRITICAL
- **Location:** Comparison 2.1 (ConditionalSignalCounter), 3.2 item 6; Plan 2.1; Breakdown 2.1b, 2.1c
- **Problem:** The original counter has two entry points. `consume(int, ...)` sits between an adapter and a gate input (orig `ConditionalSignalCounter.java:69-72`). `consume(SignalStatus, ...)` sits on a gate's output and counts how many times the whole gate matched before forwarding (orig `ConditionalSignalCounter.java:62-66`). The second form is wired with `gate1.setOutput(counter); counter.setOutput(TerminatingSignalProcessor.get())` in orig `PhreakSequencerSignalProcessorCounterTest.java` (`testSingleOutputCounter`, `testCompositeInputAndOutputCounters`), and orig `SequencerMemoryImpl.java:109-111` sizes counter memory for it. Plan 2.1 defines only `consume(int signalBitIndex, ...)` with an `outputBitIndex` field. "This gate must match three times" is no longer expressible, which breaks P13.
- **Evidence:** Confirmed.
- **Fix:** In Comparison 2.1 add: "A counter can wrap a gate input (count events) or a gate output (count gate matches)." In Plan 2.1 specify both overloads sharing one allocation-free helper:

  ```java
  // returns 0 = no change, 1 = became matched, 2 = stopped matching
  private int count(SequenceMemory memory) { ... }

  public void consume(int signalBitIndex, SequenceMemory memory, ValueResolver vr) {   // input counter
      int r = count(memory);
      if (r == 1) output.consume(signalBitIndex, memory, vr);
      else if (r == 2) memory.getSequence().fail(memory, vr);
  }
  public void consume(SequenceMemory memory, ValueResolver vr) {                        // output counter
      int r = count(memory);
      if (r == 1) output.consume(memory, vr);
      else if (r == 2) memory.getSequence().fail(memory, vr);
  }
  ```

  Drop the `outputBitIndex` field (the adapter already passes the bit). Add to chunk 2.1c: size counter memory as the original does (input counters plus one for each gate whose output is a counter), and add tests ported from `testSingleOutputCounter` and `testCompositeInputAndOutputCounters`.

#### ACC-3 — The original's `nor` can never be true and its `nand` computes NOR; the Plan restores both verbatim

- **Severity:** CRITICAL
- **Location:** Comparison 2.1 (Gates table), 3.2 item 7; Plan 1.3; Breakdown 1.3
- **Problem:** A gate calls `predicate.test(currentMatched, allMatched)` (PR `LogicGate.java:115`). `allMatched` is non-zero for any gate with an input. orig `Gates.java:9` `nor` is `(a | b) == 0`, which is false whenever `b != 0`, so a NOR gate never matches. orig `Gates.java:11` `nand` is `(a & b) == 0`, which is true when no input is set: that is NOR, not NAND. Plan 1.3 copies both lines. Chunk 1.3 then asks for tests "covering all truth table values", which would fail against the functions as written, or be written to match them.
- **Evidence:** Confirmed by reading; no original test calls either function.
- **Fix:** Comparison 2.1: add "the original's `nor` is unsatisfiable and its `nand` implements NOR". Plan 1.3: replace the two lines with

  ```java
  public static boolean nor(long a, long b)  { return (a & b) == 0L; }   // no input matched
  public static boolean nand(long a, long b) { return (a & b) != b; }    // not every input matched
  ```

  and state that both are true on an empty gate, so a NOR or NAND gate matches at activation (PR `LogicGate.java:183`) unless it carries a timer (see DES-9).

#### ACC-4 — The original's `DelayFromActivatedTimer` never propagates a match

- **Severity:** MODERATE
- **Location:** Comparison 3.2 item 8, 2.1 ("What's removed"); Plan 2.2
- **Problem:** In the original, `matched()` is empty with the propagate call commented out (orig `LogicGate.java:249-251`), and the job is scheduled with action type `TIMEOUT` (orig `LogicGate.java:243`), whose action only fails an unmatched gate (orig `LogicGate.java:398-405`). A gate with this timer that matches before the deadline never advances. The original test `testDelayFromActivation` asserts queue sizes only. G5 tells the implementer to compare against the original's behaviour, and there is no working behaviour to compare against.
- **Evidence:** Confirmed.
- **Fix:** Comparison 3.2 item 8: append "(unfinished in the original: a match is held and never released)". Plan 2.2: state that the intended behaviour is defined by the Plan, not the original, and that G5 step 3 does not apply to this class.

#### ACC-5 — The AlphaAdapter fix does not cover removal of the captured `next` filter

- **Severity:** MODERATE
- **Location:** Comparison 2.4, 3.3 item 3, 3.4 item 6
- **Problem:** The PR captures `next` before `assertObject` (PR `SequenceNode.java:348`). If the delivery removes `next` from the active list, `LinkedList.remove` nulls its `next` pointer (PR `LinkedList.java:180-181`, `197-198`), so the loop visits the removed filter and then stops. Any filter after it is skipped. Trace in BUG-1. The Comparison presents the fix as complete.
- **Evidence:** Reproduced. `SequencingReviewReproducerTest.bug1_eventReachesFilterListedAfterAnEmptiedFilter` fails on the PR code.
- **Fix:** Comparison 3.4 item 6: add "This covers removal of the filter being delivered. Removal of the following filter during the same delivery still ends the loop early; Plan 6.13 Tier 1 removes the list and with it the problem." Then apply BUG-1.

#### ACC-8 — Comparison 3.4 item 5 describes an API and a memory layout the PR does not have

- **Severity:** MODERATE
- **Location:** Comparison 3.4 item 5; Plan 3.1 ("Data model reconciliation")
- **Problem:** Three statements do not match the code.
  1. `memory.getData(filterIndex)` does not exist. `SequenceMemory` has `setData` and `clearData` only (PR `Sequence.java:305-311`). Reads go through `SequencerMemory.getData().getOrNull(...)` (PR `LambdaConsequence.java:133,412`).
  2. "Each `SequenceMemory` has its own `CircularArrayList`": the one sequence memory is given the sequencer memory's list (PR `Sequencer.java:48`, `SequencerMemoryImpl.java:61,73-75`).
  3. "Direct indexed access vs offset-based access ... no addition": the original's hot path is an append (orig `SignalAdapter.java:22`, `CircularArrayList.java:31-34`); offsets are used only when a sub-sequence starts or ends.

  Point 2 matters to the Plan: the consequence reads the root list by filter index, and filter indexes are node-wide (PR `PhreakNodeFactory.java:183-200`). See DES-7.
- **Evidence:** Confirmed.
- **Fix:** Rewrite the "PR approach" paragraph: "`SignalAdapter.receive()` stores the fact at `filterIndex` in the list owned by `SequencerMemoryImpl`; the consequence reads the same list by filter index. Filter indexes are assigned per pattern across the whole node." Delete the "no addition" bullet.

#### ACC-10 — A second allocation on the beta path is not listed

- **Severity:** MODERATE
- **Location:** Comparison 3.6 item 2; Plan 1.2; Breakdown 1.2
- **Problem:** A step with more than one constraint is wrapped in `CombinedConstraint` (PR `PhreakNodeFactory.java:193-196`). Its `isAllowedCachedLeft` calls `beta.createContext()` for each beta child on every evaluation (PR `drools-base/.../rule/constraint/CombinedConstraint.java`, method `isAllowedCachedLeft`). Caching the outer context in `DynamicFilter`, as Plan 1.2 describes, leaves these allocations in place. Chunk 1.2's check ("`test()` has ZERO `new` calls") passes while the path still allocates, and G2 step 2 does not look inside callees.
- **Evidence:** Confirmed.
- **Fix:** Comparison 3.6 item 2: add "`CombinedConstraint.isAllowedCachedLeft()` also creates one context per beta child per call." Plan 1.2: add "`CombinedContextEntry` holds a `ContextEntry[]` with one entry per beta child, created in `createContext()`; `updateFromTuple` updates each; `isAllowedCachedLeft` reuses them." Breakdown 1.2: add the file and the step, and change the check to "no `createContext()` call is reachable from `DynamicFilter.assertObject()`".

#### ACC-13 — The "match-monotonic" timer check is listed as preventing a race it does not prevent

- **Severity:** MODERATE
- **Location:** Comparison 2.1 (LogicGate, "What's improved", second bullet); Plan 2.2 ("monotonicity guard (from PR)")
- **Problem:** The timer action fails the sequence unless `isLogicGateMatched(gateIndex)` (PR `LogicGate.java:337-340`). A gate that matches clears that flag again before the step advances: `propagate` calls `resetPrior`, which resets a non-revertable gate (PR `LogicGate.java:159-172`, `Sequence.java:349-352`), and `deactivate` resets it again (PR `LogicGate.java:203`). An action that was already queued when the match arrived therefore finds the flag false and fails the sequence. Trace in BUG-2.
- **Evidence:** Reproduced. `SequencingReviewReproducerTest.bug2_staleStepTimeoutActionDoesNotFailAnAdvancedSequence` fails on the PR code: the action finds the flag false and fails a sequence that had advanced.
- **Fix:** Reword the bullet to "the timer action checks the gate's matched flag before failing; the flag is cleared on propagation, so this does not cover an action queued before the match (see review finding BUG-2)". Plan 2.2 must not reuse the check (DES-9).

#### ACC-6 — The epoch guard's rationale describes a failure the original cannot produce

- **Severity:** MINOR
- **Location:** Comparison 3.4 item 4 (and 3.3 item 1)
- **Problem:** The text says the original delivers one event twice, or recurses without end, when a step transition registers a new adapter on the filter being iterated. In the original, every signal that activates new adapters first deactivates the delivering adapter (the step is deactivated before the next is activated, orig `Sequence.java:187-191`), and removal nulls that adapter's `next`. The loop at orig `DynamicFilter.java:45` then ends. What the original loses is the remaining adapters, which belong to other left tuples. The double delivery becomes reachable only once `next` is captured first, as the PR does at `DynamicFilter.java:69`; the guard is what makes that capture safe on a restart to the same step. The snippet also shows `int startEpoch` and a skip; the code uses `long` and `break` (PR `DynamicFilter.java:61,66-68`).
- **Evidence:** Traced in the source at the lines cited; not run, because the original repository was not built. The PR half is run: the PR's sequence tests pass with the capture and the guard in place.
- **Fix:** Replace the "Original approach" paragraph with: "No guard, and `signal.getNext()` is read after `receive()`. When the delivery deactivates the delivering adapter, its `next` is nulled and the remaining adapters, which belong to other left tuples, never see the event." Replace the "PR approach" opening with: "The PR captures `next` before `receive()`, which fixes the lost deliveries, and adds the epoch guard so that an adapter appended during the delivery (a restart or loop back to the same step) does not receive the event that created it." Correct the snippet to `long` and `break`.

#### ACC-7 — The LogicCircuitStep guard's rationale attributes a PR behaviour to the original

- **Severity:** MINOR
- **Location:** Comparison 3.4 item 12 (and 3.3 item 2)
- **Problem:** The text says `gate.activate()` can trigger a signal "because a matching fact is already in working memory". Neither implementation replays working memory on activation. The original's `activate` never evaluates the predicate (orig `LogicGate.java:166-177`), so it cannot advance the step. The PR's `activate` does evaluate it (PR `LogicGate.java:183`), which is new behaviour, and the guard protects against that. The snippet also places the check after `gate.activate()`; the code checks before it (PR `LogicCircuitStep.java:42-45`).
- **Evidence:** Confirmed.
- **Fix:** Replace the trigger description with: "The PR evaluates the gate's predicate at activation, so a gate that is true with no inputs (XNOR, and NOR/NAND once restored) can advance the step from inside `activate()`. The original never evaluated at activation and had no such path." List activation-time evaluation as its own item in 3.3.

#### ACC-9 — Comparison 3.4 item 8 contradicts the Gates table and misquotes `LogicGate.consume()`

- **Severity:** MINOR
- **Location:** Comparison 3.4 item 8
- **Problem:** The text says an original XOR gate "would match on the first [input] and stay matched after the second". Per the Comparison's own Gates table and orig `Gates.java:13-16`, the original `xor` never returns true, so the gate never matched. The quoted PR code is not the PR's: the real branch is `else if (!matched && statusCanRevert)`, and it prefers `reversionOutput` and otherwise uses `instanceof LogicGateOutputSignalProcessor` (PR `LogicGate.java:124-137`). `statusCanRevert` is also set on any gate with a revertable input, not only XOR/XNOR (PR `KiePackagesBuilder.java:791-797`).
- **Evidence:** Confirmed.
- **Fix:** Replace the first paragraph with: "Gates were match-monotonic and nothing ever sent `UNMATCHED`. With `xor` corrected, a gate would still match on its first input and have no way to unmatch on the second." Replace the snippet with the code at PR `LogicGate.java:117-138`. Add: "A gate is also revertable when any of its input gates is."

#### ACC-11 — Plan 1.1's stated gain does not exist for the one-target case

- **Severity:** MINOR
- **Location:** Comparison 3.6 item 1; Plan 1.1 ("Performance gain")
- **Problem:** The Plan says the switch "eliminates virtual dispatch overhead for the common 1-target case (direct field access vs single-element array)". The PR has no array: it holds `gate` and `index` in final fields and calls directly (PR `LogicGateOutputSignalProcessor.java:25-26,34-36`). Adding `switch (count)` puts a field load and a branch in front of that call. For the only topology that exists today there is nothing to gain; the gain is for fan-out that nothing builds.
- **Evidence:** Confirmed (no array in the PR). Measured (`sequencing-review-bench`, `outputDispatch`): PR 6.03 ns, switch as in Plan 1.1 6.11 ns, error ±0.15 to ±0.18. The switch neither gains nor costs anything measurable for one target.
- **Fix:** Replace the "Performance gain" sentence with: "Restores fan-out to 2-4 parents without extra processor objects. The one-target path must stay as cheap as today."

#### ACC-12 — Several quoted PR snippets differ from the source

- **Severity:** MINOR
- **Location:** Comparison 2.1 (TerminatingSignalProcessor), 3.4 items 9, 10, 11; Plan 6.9, 7.1, 7.5
- **Problem:**
  - `TerminatingSignalProcessor.MATCH` and `VetoSignalProcessor.INSTANCE` are private and reached through `get()` (PR `TerminatingSignalProcessor.java:25,30`, `VetoSignalProcessor.java:76,80`). The Comparison quotes a `public static final` field, Plan 6.9 compares against `TerminatingSignalProcessor.MATCH`, and Plan 7.5 proposes renaming a field no caller can see.
  - 3.4 item 10 quotes `this.windowSize = Integer.highestOneBit(capacity - 1) << 1`. The code keeps `windowSize = capacity` and puts the rounded value in `arrayCapacity` (PR `CircularArrayList.java:40-43`). "20-40x faster index computation" is an estimate for a divide against an AND, not a measurement.
  - 3.4 item 11 quotes `createLeftTuple(..., false)`, `notifyRuleLinkSegment(reteEvaluator)` and `forceFlushLeftTuple(childLeftTuple, ...)`. The code passes `true`, notifies with `nodePosMaskBit` only when the staged set was empty, and flushes with a new `TupleSetsImpl` (PR `SequencerMemoryImpl.java:124-140`).
  - Plan 7.1 gives the current constructor as eight positional parameters starting `(gateIndex, totalInputs, predicate, output, timer, ...)`. The real constructors take five or six, starting with the predicate; output, timer, input gates and reversion output are setters (PR `LogicGate.java:53,71-72,85-103`).
- **Evidence:** Confirmed.
- **Fix:** Replace each snippet with the cited source lines. Plan 6.9: use `TerminatingSignalProcessor.get()`. Plan 7.5 row 1: mark the rename as private-field-only, or drop it (Hard Rule 4). Change "20-40x faster" to "one AND instead of one integer divide".

#### ACC-14 — "Sequence becomes a pure data holder" overstates the PR

- **Severity:** MINOR
- **Location:** Comparison 3.4 item 2
- **Problem:** `Sequence.fail()` deactivates the current step and marks the memory terminal without consulting the controller (PR `Sequence.java:164-171`), and `Sequencer.stop()` does the same (PR `Sequencer.java:53-63`). Neither tells a `TimeoutController` to cancel its job. Two lifecycle transitions therefore live outside "the one class".
- **Evidence:** Confirmed.
- **Fix:** Change the sentence to "`start`, `next` and `restart` are routed through the controller. `fail` and `stop` are still implemented on `Sequence` and `Sequencer`." See DES-5 for where the Plan should put them.

#### ACC-15 — PR changes that the Comparison does not list

- **Severity:** MINOR
- **Location:** Comparison 3.3, 3.6
- **Problem:** Found while reading; none has a row.
  - Improvement: `SequenceNodeMemory.filters` is sized by filter count (PR `SequenceNode.java:142`); the original sizes it by alpha-adapter count (orig `SequenceNode.java:142-143`), which overflows when a type has more than one filter.
  - Improvement: `cancelJobHandle` skips a null handle (PR `Sequence.java:373-381`); the original passes null to `removeJob` (orig `Sequence.java:637-644`).
  - Improvement: `& mask` handles `head == 0` in `getHead()`; the original's `(head-1) % capacity` yields -1.
  - New behaviour: predicate evaluated at activation (PR `LogicGate.java:183-192`). See ACC-7.
  - Regression: `match()` allocates a `TupleSetsImpl` per completed sequence (PR `SequencerMemoryImpl.java:139`). See PERF-6.
  - Regression: `SequenceController.next()` has an empty default body (PR `Sequence.java:189-191`), so a controller that omits it compiles and never advances. See READ-3.
  - Not restored anywhere: `Sequencer.stop()` walking the stack (orig `Sequencer.java:41-49`). Comparison 2.2 notes the change; 3.2 and the Plan do not act on it. See DES-5.
- **Evidence:** Confirmed.
- **Fix:** Add the first four to 3.3, the two regressions to 3.6, and the last to 3.2 item 1's parenthesis ("..., push/pop, stack-walking `stop`").

---

## Objective 2: Would the designs work?

### Verdicts

| Design | Verdict | Findings |
|---|---|---|
| `LoopController` (Plan 3.3) | Fails at every depth, for both looping and finishing | DES-1, DES-2, DES-5, DES-6 |
| `CompositeController` (Plan 3.4), Loop + Timeout | Fails at `start()` | DES-3, DES-4 |
| `ConditionalSignalCounter` (Plan 2.1) | Signal path allocates nothing; the input-counter trace works; reset wiring and one cross-reference are wrong | DES-11, ACC-2 |
| Sub-sequence data isolation (Plan 3.1, 3.2) | Fails: allocates on every activation, aliases slots, and hides sub-sequence facts from the consequence | DES-7 |
| `matchedMask` (Plan 2.3) | Works for set, clear and test; fails on reset-one versus reset-all and on the bound | DES-8 |

Other designs traced because the five depend on them: delay timers (DES-9), package-private registers (DES-10), bitmask adapter dispatch (DES-12), early-return branching (DES-13), final fields on `LogicGate` (DES-14).

### Traces of the designs as written

**T1. Loop, root sequence, steps `[s0, s1]`, `LoopController` installed.** The gate of `s1` matches. `TerminatingSignalProcessor.consume` calls `Sequence.next` (PR `TerminatingSignalProcessor.java:36`), which calls `controller.next` (PR `Sequence.java:155-157`). Plan 3.3 `next()` calls `DefaultController.getInstance().next(...)`. That method deactivates `s1`, increments the step to 2, and calls `end(...)` on itself (PR `Sequence.java:209-216`). `DefaultController.end` calls `match()` (PR `Sequence.java:220-222`). The rule fires after the first pass. `LoopController.end` is never entered, the count stays 0, and the sequence stays at `step == 2`. Looping again and finishing both fail.

**T2. The same, with `next()` changed to reach `LoopController.end`.** The count becomes 1 and the predicate is true. `restart()` reads `steps[memory.getStep()]` with the step at 2 and throws `ArrayIndexOutOfBoundsException`. If that is fixed too, `restart()` calls `clearData()`, and chunk 3.3a step 2 resets the count in `clearData()`, so the count returns to 0 on every iteration and a predicate such as `count < 3` never becomes false: the loop never finishes.

**T3. Loop, sub-sequence one level deep.** Nothing in the Plan or Breakdown pushes the root: the PR's `Sequencer.start` creates the root memory and starts it (PR `Sequencer.java:47-51`), and chunks 3.1a/3.1b add stack methods only. With the Plan's `SequenceStep.activate`, the stack is `[child]`, depth 1. When the child finishes, `completeSequence` tests `getStackDepth() > 1`, which is false, and calls `match()`. The rule fires when the sub-sequence completes. The child is never popped and the root never advances.

**T4. The same, assuming the root is pushed.** Stack `[root, child]`. The child finishes: `completeSequence` pops the child and calls `root.next`. `DefaultController.next` deactivates the root's current step, which is the `SequenceStep`, and Plan 3.2 `deactivate()` calls `popSequence()` again. The root is popped while it is still running. The root then continues only because its memory was passed by reference.

**T5. Loop, two levels deep.** Stack `[root, A, B]`. `B` finishes: pop gives `[root, A]`; `A.next` deactivates its `SequenceStep`, which pops `A`: `[root]`. `A` carries on to its remaining steps. When `A` finishes, the depth is 1, so `completeSequence` calls `match()`. The rule fires while the root is still on the step that contains `A`.

**T6. Composite(Loop, Timeout), `start()`.** `primary.start` sets step 0 and activates it. The modifier's `start` is `TimeoutController.start`, which calls `super.start` (PR `Sequence.java:411-412`): step 0 is activated a second time. `LogicGate.activate` calls `activateSignalAdapter`, which finds the slot occupied and throws `RuntimeException("Defensive coding, this should not be re-entrant")` (PR `Sequence.java:314-316`). The composite cannot start any sequence whose first step has a filter.

**T7. Composite, normal completion (assuming T6 is fixed).** `CompositeController.next` calls `primary.next`; by T1 that ends inside the primary. `CompositeController.end` is never called and the deadline job is not cancelled. If `end` is made reachable, the modifier runs first: `TimeoutController.end` cancels the job and calls `super.end`, which calls `match()` (PR `Sequence.java:424-431`). The primary's `end` then runs. On the final iteration the rule fires twice. On a non-final iteration the rule fires and the loop restarts.

**T8. Composite, looping again.** The modifier's `end` has cancelled the deadline. `LoopController.restart` calls its own `start`, so the deadline is not re-armed. Every iteration after the first runs with no deadline.

**T9. Composite, timeout expiring.** `SequenceTimerAction` calls `Sequence.fail`, which deactivates the current step and marks the memory terminal (PR `Sequence.java:164-171`, `504-513`). No controller is involved, which is correct for the job that fired. In a sub-sequence the child is left on the stack in a terminal state; the parent has no active adapters and never advances or fails.

**Answers to the three questions for the composite:** step 0 is activated twice at start (T6); a parent is popped while running (T4, T5), and no popped memory is dereferenced after being freed, because memories are retained in `sequenceMemories`; the deadline is not cancelled on completion and not re-armed on loop (T7, T8).

### Corrected controller and stack design

This one design replaces Plan 3.1 (stack), 3.2 (`SequenceStep`), 3.3, 3.4 and 3.5. It is referenced by DES-1 to DES-7. It allocates nothing, adds one interface dispatch only when a composite is installed, and keeps the PR's rule that the controller owns `start`, `next` and `restart`.

```java
public interface SequenceController {          // no default bodies
    void start(SequenceMemory m, ValueResolver vr);
    void next(SequenceMemory m, ValueResolver vr);
    void end(SequenceMemory m, ValueResolver vr);
    void restart(SequenceMemory m, ValueResolver vr);
}

public static class DefaultController implements SequenceController {
    protected DefaultController() {}           // was private; subclasses need it

    public void start(SequenceMemory m, ValueResolver vr) {
        m.setStep(0);
        m.getSequence().steps[0].activate(m, vr);
    }

    public final void next(SequenceMemory m, ValueResolver vr) {   // final: the only step-advance code
        Sequence s = m.getSequence();
        s.steps[m.getStep()].deactivate(m, vr);
        int step = m.incrementStep();
        if (step < s.steps.length) {
            s.steps[step].activate(m, vr);
            return;
        }
        if (s.onEnd != null) s.onEnd.accept(m);                    // once per pass, before any clearData
        end(m, vr);                                                // virtual on this
    }

    public void end(SequenceMemory m, ValueResolver vr) {
        Sequence.complete(m, vr);
    }

    public void restart(SequenceMemory m, ValueResolver vr) {      // veto: abandon this attempt
        Sequence s = m.getSequence();
        int step = m.getStep();
        if (step < s.steps.length) s.steps[step].deactivate(m, vr);
        m.clearData();
        start(m, vr);                                              // virtual on this
    }
}

public static class LoopController extends DefaultController {
    private final Predicate<SequenceMemory> predicate;

    @Override
    public void end(SequenceMemory m, ValueResolver vr) {
        boolean again = predicate.test(m);     // test, then increment: the original's order
        m.setCount(m.getCount() + 1);
        if (again) {
            m.clearData();                     // the last step is already deactivated; do not call restart()
            start(m, vr);
        } else {
            Sequence.complete(m, vr);
        }
    }
}

public static class TimeoutController extends DefaultController {
    private final Timer timer;

    void arm(SequenceMemory m, ValueResolver vr) {   // cancel a superseded deadline, schedule a new one
        m.cancelDeadline(vr);
        ...schedule as PR Sequence.java:417-420...
    }

    @Override
    public void start(SequenceMemory m, ValueResolver vr) {
        arm(m, vr);                            // before activation: step 0 can complete synchronously
        super.start(m, vr);
    }
    // no end() override: Sequence.complete() cancels the deadline
}

public static class CompositeController implements SequenceController {
    private final DefaultController primary;         // DefaultController or LoopController
    private final TimeoutController[] modifiers;

    public void start(SequenceMemory m, ValueResolver vr) {
        for (int i = 0; i < modifiers.length; i++) modifiers[i].arm(m, vr);
        primary.start(m, vr);
    }
    public void next(SequenceMemory m, ValueResolver vr)    { primary.next(m, vr); }   // statically bound: next is final
    public void end(SequenceMemory m, ValueResolver vr)     { primary.end(m, vr); }
    public void restart(SequenceMemory m, ValueResolver vr) {
        for (int i = 0; i < modifiers.length; i++) modifiers[i].arm(m, vr);
        primary.restart(m, vr);
    }
}
```

Completion, abort, fail and stop, on `Sequence` and `Sequencer`:

```java
// Sequence — the single completion point (P12)
static void complete(SequenceMemory m, ValueResolver vr) {
    m.cancelDeadline(vr);
    SequencerMemory sm = m.getSequencerMemory();
    if (sm.getStackDepth() > 1) {
        sm.popSequence();
        SequenceMemory parent = sm.getCurrentSequence();
        parent.getSequence().next(parent, vr);
    } else {
        sm.match(vr);                          // the root stays on the stack at step == steps.length
    }
}

// Sequence — deactivate without completing
void abort(SequenceMemory m, ValueResolver vr) {
    m.cancelDeadline(vr);
    int step = m.getStep();
    if (step < steps.length) {
        steps[step].deactivate(m, vr);         // a SequenceStep aborts its child first, see below
        m.setStep(steps.length);
    }
}

public void start(SequenceMemory m, ValueResolver vr) {   // entry from Sequencer.start and SequenceStep.activate
    m.setCount(0);
    m.clearData();                             // a restart after a left-tuple update must not see old facts (BUG-4)
    if (onStart != null) onStart.accept(m);    // once per activation, as in the original; not on loop or veto
    controller.start(m, vr);
}

public void fail(SequenceMemory m, ValueResolver vr) {    // a failure anywhere fails the whole stack, as the original did
    SequencerMemory sm = m.getSequencerMemory();
    sm.getSequencer().stop(sm, vr);
}

// Sequencer
public void start(SequencerMemory sm, ValueResolver vr) {
    SequenceMemory root = sm.getOrCreateSequenceMemory(sequence, sm.getData());
    sm.pushSequence(root);
    sequence.start(root, vr);
}

public void stop(SequencerMemory sm, ValueResolver vr) {  // takes SequencerMemory, as the original did
    SequenceMemory root = sm.getSequenceMemory(sequence);
    if (root != null) sequence.abort(root, vr);
    sm.clearStack();
}
```

`SequenceStep`:

```java
public void activate(SequenceMemory parent, ValueResolver vr) {
    SequencerMemory sm = parent.getSequencerMemory();
    SequenceMemory child = sm.getOrCreateSequenceMemory(childSequence, sm.getData());   // shared slot list, DES-7
    sm.pushSequence(child);
    childSequence.start(child, vr);
}

public void deactivate(SequenceMemory parent, ValueResolver vr) {
    SequencerMemory sm = parent.getSequencerMemory();
    if (sm.getCurrentSequence() != parent) {   // the child did not complete: the parent is restarting, failing or stopping
        childSequence.abort(sm.getSequenceMemory(childSequence), vr);
        sm.popSequence();
    }
    // after normal completion the child is already popped and this is a no-op
}
```

The stack in `SequencerMemoryImpl` is `private final SequenceMemory[] stack = new SequenceMemory[sequencer.getSequences().length]` and `private int depth`, with `push` as `stack[depth++] = m`, `pop` as `stack[--depth]` followed by nulling the slot, and `clearStack` as a fill and `depth = 0`. This replaces the Plan's `ArrayList` (see DES-5).

**Re-trace with the corrected design.**

- *Root loop, looping again:* `next` (this is the `LoopController`) deactivates `s1`, step 2, `onEnd`, `this.end` is `LoopController.end`: predicate true, count 1, `clearData`, `start` sets step 0 and activates `s0`. No out-of-range read.
- *Root loop, finishing:* predicate false, `complete`: depth 1, `match()`. One rule firing.
- *One level:* stack `[root, child]`. Child finishes: depth 2, pop to `[root]`, `root.next`: the `SequenceStep` deactivate sees the root on top and does nothing; the root advances. Root finishes: depth 1, `match()`.
- *Two levels:* `[root, A, B]`. `B` finishes: pop to `[root, A]`, `A.next`, no second pop. `A` finishes: depth 2, pop to `[root]`, `root.next`. Root finishes: `match()`.
- *Composite(Loop, Timeout), start:* `arm` schedules; `primary.start` activates step 0 once.
- *Normal completion:* `Composite.next` to `primary.next` to `LoopController.end`; when not looping, `complete` cancels the deadline before popping or matching. One rule firing.
- *Looping again:* the deadline is not touched, so it spans the whole loop.
- *Veto during a composite:* `Composite.restart` re-arms, then `primary.restart` deactivates, clears and starts.
- *Timeout expiring in a sub-sequence:* `fail` calls `Sequencer.stop`, which aborts from the root down: each `SequenceStep.deactivate` aborts and pops its child first. No adapter stays registered.
- *Left-tuple delete while a sub-sequence is active:* `doLeftDeletes` calls `stop`: the same unwinding. Every deadline is cancelled by `abort`.

Each structural controller extends `DefaultController`, so P14 item 3 holds. `TimeoutController` used alone behaves as in the PR. P11 holds: only the primary's `next` advances steps, and a modifier's one duty is `arm`.

### Findings

#### DES-1 — `LoopController` never loops (known issue 1)

- **Severity:** CRITICAL
- **Location:** Plan 3.3 `next()`; Breakdown 3.3b step 2
- **Problem:** Trace T1. Delegating to the `DefaultController` singleton runs that singleton's `end()`.
- **Evidence:** Confirmed (PR `Sequence.java:205-222`).
- **Fix:** `LoopController extends DefaultController` and does not define `next()`; `DefaultController.next` becomes `final` and its constructor `protected`. Breakdown 3.3b step 2 becomes: "Do not define `next()`. Extend `DefaultController`; the inherited `next()` calls `this.end()`."

#### DES-2 — `LoopController.restart()` reads past the step array; the count is reset on every iteration; the predicate is tested after the increment (known issue 2 and two more)

- **Severity:** CRITICAL
- **Location:** Plan 3.3 `end()` and `restart()`; Breakdown 3.3a step 2, 3.3b step 3
- **Problem:** Trace T2. Separately, the original tests the predicate before incrementing (orig `Sequence.java:241-243`), and its test with `count < 2` expects three passes and a final count of 3 (orig `PhreakSequencerSequenceLoopTest.java`, `testSequenceLoopConstraint`). The Plan increments first, which gives two passes. The Plan's Test Strategy restores that test, so it would fail.
- **Evidence:** Confirmed.
- **Fix:** Use `LoopController.end` from the corrected design: test, increment, then `clearData(); start(...)` or `complete(...)`. Do not override `restart()`. Breakdown 3.3a step 2 becomes: "Reset the count in `Sequence.start()` (activation from outside), never in `clearData()`." Breakdown 3.3b step 3 becomes: "`end()`: test the predicate, then increment the count."

#### DES-3 — `CompositeController.end()` is bypassed (known issue 3)

- **Severity:** CRITICAL
- **Location:** Plan 3.4; Breakdown 3.4 steps 2-3
- **Problem:** Trace T7. The primary's `next()` ends inside the primary, so modifiers never see completion.
- **Evidence:** Confirmed.
- **Fix:** Take timer cancellation out of the controllers. `Sequence.complete()`, `Sequence.abort()` and therefore `fail` and `stop` call `memory.cancelDeadline(vr)`. Modifiers then have no `end` duty and the bypass is harmless. Breakdown 3.4 step 3 becomes: "`end()` forwards to `primary.end()`. Deadline cancellation is in `Sequence.complete()` and `Sequence.abort()`."

#### DES-4 — `TimeoutController` cannot be used as a modifier (known issue 4)

- **Severity:** CRITICAL
- **Location:** Plan 3.4 (table "Structural vs Modifier controllers"); Comparison 3.4 item 3; Breakdown 3.4
- **Problem:** Traces T6 and T7. Its `start()` and `end()` call `super`, which activates step 0 and calls `match()`.
- **Evidence:** Confirmed (PR `Sequence.java:403-431`, `314-316`).
- **Fix:** Add `arm(...)` to `TimeoutController` as in the corrected design; `CompositeController` holds `TimeoutController[] modifiers` and calls only `arm`. `TimeoutController.start` becomes `arm` then `super.start`, and its `end` override is removed. Add to chunk 3.4 "Files": `TimeoutController`, and to "Do": "add `arm()`; `start()` calls `arm()` then `super.start()`; delete the `end()` override".

#### DES-5 — The sub-sequence stack is never given a root, is popped twice, and is not unwound on restart, fail or stop

- **Severity:** CRITICAL
- **Location:** Plan 3.1, 3.2 (`deactivate`), 3.3 (`completeSequence`); Breakdown 3.1b, 3.2
- **Problem:** Traces T3, T4, T5 and T9. In addition:
  - `Sequencer.stop` still deactivates one memory (PR `Sequencer.java:53-63`). With a child active, `doLeftDeletes` (PR `SequenceNode.java:503-504`) deactivates the root's `SequenceStep`, which pops and nothing else. The child's signal adapters stay registered on the node-level filters after the left tuple is gone, keep receiving events, and can reach `match()` for a deleted tuple.
  - A veto in a parent while a child is active: the default `restart` deactivates the `SequenceStep` and restarts. The child's adapters are still in `activeSignalAdapters`, so the child's next activation throws at PR `Sequence.java:314-316`.
  - Plan 3.1 stores the stack in an `ArrayList`, against P10 and Hard Rule 2.
- **Evidence:** Confirmed (T3-T5 by trace against the Plan's code; the leak by reading `Sequencer.stop` and `SequenceNode`).
- **Fix:** Adopt `Sequence.complete`, `Sequence.abort`, `Sequencer.start`/`stop` and `SequenceStep` from the corrected design, and the array stack. Changes to the Breakdown: 3.1a adds `clearStack()` to the interface; 3.1b uses `SequenceMemory[]` plus `int depth` and its check reads "no `ArrayList` in `SequencerMemoryImpl`"; add a chunk "3.1c — `Sequencer.start` pushes the root, `Sequencer.stop(SequencerMemory)` aborts from the root and clears the stack; update the two call sites in `SequenceNode`" depending on 3.1b; 3.2 step 3 becomes "`deactivate()`: if the child is still above the parent on the stack, abort it and pop; otherwise do nothing". Add tests to 3.2b: delete the left tuple while a child is active, then insert an event the child was waiting for and assert no adapter fires; veto in the parent while the child is active.

#### DES-7 — Sub-sequence data isolation as designed allocates, aliases and hides data

- **Severity:** CRITICAL
- **Location:** Plan 3.1 ("Data model reconciliation"), 3.2, 4.5; Breakdown 3.2, 4.5, 4.6a
- **Problem:** Four separate failures.
  1. *Allocation on every activation.* The Plan 3.2 sketch evaluates `new CircularArrayList<>(...)` as an argument before `getOrCreateSequenceMemory` decides whether a memory exists. The paragraph below the sketch says to reuse; the sketch does not. In a 100-pass loop over a sub-sequence that is 100 lists.
  2. *`clearData()` is not called on reuse.* `getOrCreateSequenceMemory` returns the existing memory untouched (PR `SequencerMemoryImpl.java:92-113`).
  3. *Slot aliasing.* `filterIndex` is the pattern's index across the whole node (PR `PhreakNodeFactory.java:183-200`; assigned from one shared list at PR `KiePackagesBuilder.java:756,764`). A child list sized `max(childFilterCount, 4)` is indexed with node-wide values through `index & mask` (PR `CircularArrayList.java:59-60`). A child that owns filters 1 and 5 with capacity 4 writes both to slot 1. `childSequence.getFilterCount()` does not exist either.
  4. *The consequence cannot see sub-sequence facts.* It reads `sequencerMemory.getData().getOrNull(filterIndex)` (PR `LambdaConsequence.java:133,412`), which is the root list. A fact matched inside a sub-sequence would be in the child's list, and the variable resolves to null. Plan 4.5 says the consequence "traverses the stack", but when the rule fires only the root is on it.
- **Evidence:** Confirmed.
- **Fix:** Keep one slot list per `SequencerMemoryImpl` (the existing `events`), shared by every sequence of the node. Node-wide filter indexes make slots distinct without bookkeeping, the consequence path is unchanged, and nothing is allocated per activation. Isolation becomes a rule about clearing: a sequence clears only the slots it owns.
  - `Sequence` gets `private int[] ownedSlots`, computed once in `populateLogicGates()`: the filter indexes of its gates, plus the `ownedSlots` of each child sequence, plus its `outputSlot` if any (restore `LogicGate.getFilterIndexes()`, which the original had at orig `LogicGate.java:53-55`).
  - `SequenceMemory.clearData()` becomes `for (int i = 0; i < owned.length; i++) data.set(owned[i], null);`.
  - `SequenceStep.activate` passes `sm.getData()` (see the corrected design).
  - Plan 3.1: delete "Each sub-sequence gets its own CircularArrayList". Plan 4.5: replace the paragraph with "All sequences of a node share one slot list indexed by node-wide filter index. A sequence clears only its own slots and those of its descendants." Breakdown 4.5 test: "a child loop pass clears the child's slots and leaves a parent slot written before the child started". Breakdown 3.2 check: "`SequenceStep.activate` contains no `new`".

#### DES-8 — `matchedMask`: the bound is not enforced and "reset" is ambiguous (known issue 5 and one more)

- **Severity:** CRITICAL
- **Location:** Plan 2.3; Breakdown 2.3a steps 1, 3; 2.3b
- **Problem:** Every use of `gateMatched` today goes through three methods: test (PR `Sequence.java:273-275`), set or clear (`277-279`), and reset of one gate (`349-352`). Their callers are PR `LogicGate.java:117,118,125,127,145,149,152,183,184,337`. Set, clear and test translate directly to the Plan's bit operations and work.

  *Reset.* The Plan says the current reset is `Arrays.fill(gateMatched, false)` and that it becomes `matchedMask = 0L`. There is no `Arrays.fill` and no reset-all in the PR; the only reset is per gate. Chunk 2.3a step 3 repeats the instruction. Applied to `resetLogicGateMemory`, it clears every gate whenever one gate resets. Trace, for a step `and(oneOf(A, B), C)` with gates `g0 = A`, `g1 = B`, `g2 = xor` (revertable), `g3 = C`, `g4 = and`: A arrives; `g2` matches and sets its bit; `g2.propagate` calls `resetPrior`, which resets `g0` and `g1` (PR `LogicGate.java:164-167`); with reset-all, `g2`'s own bit is cleared. B arrives; `g2` evaluates false, but the reversion branch requires `isLogicGateMatched(g2)` (PR `LogicGate.java:124-125`), which is now false, so no veto fires. C arrives and the step advances although both A and B matched.

  *Bound.* The constructor check at PR `LogicGate.java:59-63` limits the inputs of one gate. `matchedMask` is indexed by `gateIndex`, which counts gates across the whole sequence: one per pattern plus one per composite and per absence guard (PR `KiePackagesBuilder.java:616,773,800`). `gateMemory` is sized by that count with no limit (PR `SequencerMemoryImpl.java:102`). Java masks a `long` shift count to six bits, so gate 64 uses bit 0. A sequence of 33 `or(a, b)` steps has 99 gates.
- **Evidence:** Confirmed.
- **Fix:**
  - Plan 2.3 "Current" block: replace the reset line with "`resetLogicGateMemory(i)`: `gateMatched[i] = false`". "Proposed": "`resetLogicGateMemory(i)`: `matchedMask &= ~(1L << i)`. There is no reset-all." Breakdown 2.3a step 3 becomes: "`resetLogicGateMemory(gateIndex)` clears that gate's bit only." Add the test above (`and(oneOf(A, B), C)`: A, B, C must restart, not advance).
  - Replace the sentence "The bounds check in the LogicGate constructor ... already enforces this" with one of two enforced bounds. Recommended: index the mask by the gate's position in its step, because only one step's gates are live at a time. `LogicGate` gets `final long matchedBit`, passed to the constructor as `1L << positionInCircuit`; `LogicCircuit`'s constructor throws `IllegalArgumentException` when `gates.length > Long.SIZE`. This keeps sequences of any length and removes the shift. Alternative: keep `1L << gateIndex` and throw in `Sequence.populateLogicGates()` when `gates.length > Long.SIZE`; this rejects long sequences the PR accepts today and must be listed as a restriction.
  - Apply the same rule to `counterMatchedMask` in 2.3b: throw when a step (or sequence, under the alternative) has more than 64 counters.
  - Remove the `gateMemory.length + counterMemories.length` sizing at PR `Sequence.java:262` in 2.3a.

#### DES-9 — The delay timers in Plan 2.2 never release a match

- **Severity:** CRITICAL
- **Location:** Plan 2.2; Breakdown 2.2a, 2.2b
- **Problem:**
  1. `LogicGate.consume` sets the matched flag before it calls `propagationTimer.matched` (PR `LogicGate.java:117-120`). Both delay timers hold the match without propagating, so the flag stays true. The Plan's unified timer action starts with `if (memory.isLogicGateMatched(gateIndex)) return;`. When the delay expires the action returns and the gate never propagates. Both delay timers are inert.
  2. `LogicGate.activate` calls `propagationTimer.activated` only in the `else` branch (PR `LogicGate.java:183-192`). A gate that is true at activation (NOR, NAND, XNOR) takes the first branch and calls `matched`; `DelayFromActivatedTimer` never schedules. "None of these within T" hangs.
  3. The sketches do not match the PR's types: `PropagationTimer` methods take `(SequenceMemory, ValueResolver)` and the third is `failed`, not `deactivated` (PR `LogicGate.java:210-221`); the timer holds its gate (PR `LogicGate.java:228-235`); `createTrigger` is called with three arguments (PR `LogicGate.java:239`); `LogicGateTimerJobContext` takes three (PR `LogicGate.java:286-287`); `gate.propagateMatch`, `gate.propagateFail`, `gate.getPredicate` and `gate.getAllMatched` do not exist.
  4. The check the Plan reuses does not protect against a stale action (ACC-13, BUG-2).
- **Evidence:** Confirmed.
- **Fix:** Rewrite Plan 2.2 on the PR's interface.
  - Both timers: constructor `(LogicGate gate, Timer timer)`; `failed()` cancels the job.
  - `DelayFromActivatedTimer.activated()` schedules; `matched()` does nothing.
  - `DelayFromMatchTimer.matched()` schedules.
  - `LogicGate.activate()`: call `propagationTimer.activated(...)` before evaluating the predicate, in both branches.
  - Timer action, with the stale-action check from BUG-2 first:

    ```java
    if (ctx.stepEpoch != memory.getStepEpoch()) return;          // the step moved on since this job was scheduled
    if (ctx.kind == TIMEOUT) { sequence.fail(memory, vr); return; }
    if (memory.isLogicGateMatched(gateIndex)) gate.propagate(memory, vr);   // delay elapsed, match held: release it
    else sequence.fail(memory, vr);                                         // delay elapsed, no match
    ```

    `kind` is a `final int` on the job context, as the original had (orig `LogicGate.java:308-309,318`). The context already exists per scheduled job, so this allocates nothing new.
  - Breakdown 2.2a: add "Files: `LogicGate.activate()`" and the reordering step. Breakdown 2.2c: add "NOR gate with `DelayFromActivatedTimer`: no event within the delay advances the step; an event within the delay fails it".

#### DES-12 — Bitmask adapter dispatch (Plan 6.1) assumes a filter serves one sequence memory

- **Severity:** CRITICAL
- **Location:** Plan 6.1, 6.13 Tier 1; Breakdown 6.1a, 6.1b, 6.13a
- **Problem:** A `DynamicFilter` belongs to the node memory and is shared by every left tuple (PR `SequenceNode.java:200,278-291`; `SequencerMemoryImpl.java:143-146`). Each left tuple registers its own adapter on it (PR `Sequence.java:318-328`). The number of adapters on a filter is the number of left tuples currently in that step, which has no bound. Plan 6.1 gives each filter a `SignalAdapter[]` and one `long activeAdapters`, "bounded at 64 adapters per filter", and does not say what "adapter N" is. With 65 left tuples in one step the design has no bit for the 65th.

  Two further problems. The sketch iterates a snapshot (`long active = this.activeAdapters`), so an adapter deactivated by an earlier adapter's delivery still receives the event; with hand-wired circuits where two gates of one step share a filter, that advances two steps on one event. And the sketches call `adapter.receive(handle, memory, vr)` and `filter.assertObject(handle, memory, vr)`; the real signatures are `receive(ValueResolver, FactHandle)` and `assertObject(FactHandle, ValueResolver)` (PR `SignalAdapter.java:53`, `DynamicFilter.java:58-59`).
- **Evidence:** Confirmed.
- **Fix:** Keep filters node-level and replace the list with a dense array, which removes the pointer chasing without a 64 bound:

  ```java
  private SignalAdapter[] adapters = new SignalAdapter[4];
  private int size;

  void addSignalAdapter(SignalAdapter a) {      // cold: step activation
      if (size == adapters.length) adapters = Arrays.copyOf(adapters, size << 1);
      a.setRegistrationEpoch(deliveryEpoch);
      a.slot = size;
      adapters[size++] = a;
  }
  void removeSignalAdapter(SignalAdapter a) {   // swap-remove, O(1)
      SignalAdapter last = adapters[--size];
      adapters[a.slot] = last;
      last.slot = a.slot;
      adapters[size] = null;
  }
  ```

  Delivery walks from `size - 1` down to 0, so an adapter appended during the delivery lands at an index already passed, and an adapter that removes itself is replaced by one that was already delivered. One case remains: a delivery that removes an adapter at a lower index moves an already-delivered adapter into a slot still to be visited. Close it by turning the registration epoch into a per-delivery mark, at the same cost as today's check plus one store:

  ```java
  // on add: a.seenEpoch = deliveryEpoch;   (added during a delivery => equals startEpoch => skipped)
  SignalAdapter a = adapters[i];
  if (a.seenEpoch == startEpoch) continue;
  a.seenEpoch = startEpoch;
  a.receive(vr, handle);
  ```

  With that mark, no adapter receives one event twice and no removed adapter receives it at all. Growth allocates only when a step holds more left tuples than ever before, which is not the per-signal path; state that in Plan 6.1 as the one permitted allocation and exclude it in the Plan 6.14 test by warming to the peak tuple count. Rewrite chunk 6.1a steps 2-4 accordingly and delete "Bounded at 64 adapters per filter".

  Plan 6.13 Tier 1 is sound as a structure because the filters of one alpha adapter are fixed at build time, but it needs: a build-time throw when one object type has more than 64 filters; `activeFilterMask` re-read after each `assertObject` (`active &= mem.activeFilterMask[adapterIndex]`) so a filter emptied during the delivery is not visited; and the real `assertObject` signature.

#### DES-13 — Plan 6.8's restructured `consume()` drops the timer, `resetPrior` and reversion

- **Severity:** CRITICAL
- **Location:** Plan 6.8; Breakdown 6.8
- **Problem:** The "Current (PR)" block is not the PR's code, and the "Proposed" block returns when the predicate is false. Reversion happens exactly when the predicate is false (PR `LogicGate.java:124-137`), so an early return removes it; chunk 6.8 step 2 ("Reversion path after the common-case return") cannot be done. The proposed match path also calls `output.consume` directly, skipping `propagationTimer.matched` and `propagate`'s `resetPrior` (PR `LogicGate.java:119-123,159-162`). Followed literally (G6 says compare line by line), XOR/XNOR steps, per-step timeouts and gate re-arming all break.
- **Evidence:** Confirmed.
- **Fix:** Replace the proposed block with:

  ```java
  long[] mem = memory.getLogicGateMemory();
  long current = mem[gateIndex] | signalBitMask;
  mem[gateIndex] = current;

  if (!predicate.test(current, allMatched)) {
      if (statusCanRevert) revert(memory, vr);     // cold, separate method: PR lines 125-137
      return;
  }
  if (memory.isLogicGateMatched(gateIndex)) return;
  memory.setLogicGateMatched(gateIndex, true);
  if (propagationTimer != null) propagationTimer.matched(memory, vr);
  else propagate(memory, vr);
  ```

  Chunk 6.8 step 2 becomes: "On no-match, call `revert()` when `statusCanRevert`, then return. Move PR lines 125-137 into `private void revert(...)`." Its check becomes: "`VetoSignalProcessorTest`, `PhreakSequencerAbsentOneOfNoneOrAllStepTest` and `PhreakSequencerTimeoutTest` pass."

#### DES-6 — `onStart`/`onEnd` are wired into `DefaultController` only

- **Severity:** MODERATE
- **Location:** Plan 3.5; Breakdown 3.5 step 2, 3.7
- **Problem:** Plan 3.5 calls the callbacks from `DefaultController.start()` and `DefaultController.end()`. The Plan's `LoopController` implements the interface directly and calls neither. The original's aggregator test puts `onEnd` on a looping sub-sequence (orig `PhreakSequencerAggregatorTest.java`, `seq1.setController(new LoopController(...))`), and the original fires `onEnd` on every pass, before the controller decides whether to loop (orig `Sequence.java:193-196`). The original fires `onStart` once per activation and not on a loop pass (orig `Sequence.java:172-174`, `178-182`). The Plan's sketch also declares the two fields non-final while its Instructions line cites P6.
- **Evidence:** Confirmed.
- **Fix:** `onEnd` in `DefaultController.next()` before `end()`, and `onStart` in `Sequence.start()`, as in the corrected design. Breakdown 3.5 step 2 becomes: "Call `onStart` from `Sequence.start()` and `onEnd` from `DefaultController.next()` immediately before `end()`." Make both fields `final` and pass them through the constructor or builder; `AggregatorStep` then receives the callback through the child's construction, not through `setOnEnd`.

#### DES-10 — Plan 6.6 cannot compile, and its premise is wrong (known issue 7)

- **Severity:** MODERATE
- **Location:** Plan 6.6; Breakdown 6.6, 2.3a step 4, 6.8
- **Problem:** `SequenceMemory` is nested in `org.drools.base.reteoo.sequencing.Sequence` (PR `Sequence.java:19,230`); `LogicGate` is in `org.drools.base.reteoo.sequencing.signalprocessors` (PR `LogicGate.java:19`). Package-private fields are not visible. The stated saving ("~2ns per signal ... entry/exit bookkeeping at the bytecode level") also does not hold for compiled code: a one-line getter on a concrete class is inlined and leaves nothing behind. What the PR does pay for is calling the getter twice (PR `LogicGate.java:112-113`).
- **Evidence:** Confirmed (packages). Confirmed (inlining): `-XX:+PrintInlining` on the `gatePredicate` benchmark reports `Sequence$SequenceMemory::getLogicGateMemory (5 bytes) accessor` and `isLogicGateMatched (7 bytes) inline (hot)` inside `LogicGate::consume`.
- **Fix:** Replace Plan 6.6 with: "Read `memory.getLogicGateMemory()` once into a local `long[]` in `consume()` and `clearInputBit()`. Keep the fields private." Breakdown 6.6: rewrite to that one step, files `LogicGate.java` only, check "one `getLogicGateMemory()` call per method". Delete 2.3a step 4. In 6.8 and Plan 6.8, 6.14 and 6.16, replace `memory.gateMatched[...]` and `memory.matchedMask` with the accessors.

#### DES-11 — `ConditionalSignalCounter`: allocation-free and correct on the input path; reset wiring and Plan 4.2 are wrong

- **Severity:** MODERATE
- **Location:** Plan 2.1 (last paragraph), 4.2; Breakdown 2.1a, 2.1b step 5, 2.1d
- **Problem:** *Allocation.* The redesigned `consume()` increments a `long[]` element, calls a `LongPredicate` held in a field, reads and writes a flag, and makes one direct call. No `new`, lambda, boxing or iterator. Confirmed allocation-free.

  *Trace, counter `c == 2` on input 1 of a revertable XOR gate with a second plain input.* Event 1: count 1, not matched, nothing. Event 2: count 2, matched, flag set, `output.consume(1, ...)`; the gate has one bit, XOR is true, the gate propagates; `resetPrior` leaves a revertable gate's memory alone (PR `LogicGate.java:169-171`). Event 3: count 3, not matched, was matched: flag cleared, `Sequence.fail`. In the PR that deactivates the step and ends the sequence. This matches the original's intent (status `FAILED`, orig `ConditionalSignalCounter.java:85-93`), whose `fail` was an empty stub. The design works for this path. With sub-sequences, `fail` must take down the whole stack (corrected design above).

  Three things are wrong around it.
  1. Plan 4.2 says "the counter's output bit in the gate is set/cleared by the gate's reversion logic". Nothing clears that bit: `clearInputBit` is called only from `LogicGateOutputSignalProcessor.clearParentBit` (PR `LogicGateOutputSignalProcessor.java:50-52`). The bit is never cleared because the sequence fails first.
  2. The Plan puts counter reset in `SequenceMemory.resetLogicGateMemory(gateIndex)`. That method knows a gate index and has no map to counter indexes. Chunk 2.1b step 5 puts it in `ConditionalSignalCounter.reset()`, and 2.1d step 2 adds a third place, `deactivateSignalAdapter`.
  3. "This matches the original's behaviour": the original resets input counters in `resetPrior` (orig `LogicGate.java:156-158`), not on deactivation (orig `LogicGate.java:179-185`), and never resets a root gate's output counter.
- **Evidence:** Confirmed.
- **Fix:** Plan 2.1: `LogicGate` holds `final ConditionalSignalCounter[] inputCounters` (empty array constant when none) and, when its output is a counter, that is its `output`. One reset site per event: `LogicGate.resetPrior()` and `LogicGate.deactivate()` each loop over `inputCounters` calling `memory.resetCounterMemory(counterIndex)`; `deactivate()` also calls `output.reset(...)`, which `ConditionalSignalCounter` implements as `memory.resetCounterMemory(counterIndex)` and the other processors already implement as no-ops, except `TerminatingSignalProcessor.reset`, which throws (PR `TerminatingSignalProcessor.java:44-47`) and must become a no-op. Replace the sentence "This matches the original's behaviour" with "The original reset input counters when the gate propagated; resetting on deactivation as well is new and is what makes loop passes start from zero." Plan 4.2: replace the "Implementation" paragraph with "A counter that stops matching fails the sequence; the gate's bit is not cleared." Breakdown 2.1d: step 1 becomes the two loops above; delete step 2.

#### DES-14 — Not every `LogicGate` field can be final

- **Severity:** MODERATE
- **Location:** Plan 6.11 (table row LogicGate), 7.9; Breakdown 6.11a
- **Problem:** A child's `output` refers to its parent (PR `KiePackagesBuilder.java:807`), and the parent's `inputGates` refers to its children (PR `KiePackagesBuilder.java:805`). A `TimeoutTimer` holds its gate and the gate holds the timer (PR `KiePackagesBuilder.java:647,660`). Each pair is a cycle, so one side of each must be assigned after construction. Chunk 6.11a's check ("every non-static instance field on LogicGate has `final`") cannot pass. The Plan's field list also names `totalInputs` and `timer`, which are not fields (the timer field is `propagationTimer`, PR `LogicGate.java:51`), and omits `inputGates`.
- **Evidence:** Confirmed.
- **Fix:** Build parents first: construct the parent gate, then each child with `output` passed to its constructor, then give the parent its inputs through one package-private `wireInputs(LogicGate[])` called once. Timers stop holding the gate: `PropagationTimer` methods receive the gate as a parameter, which also matches the Plan 2.2 sketches. Plan 6.11 row becomes: "`gateIndex`, `allMatched`, `predicate`, `output`, `reversionOutput`, `propagationTimer`, `filterIndexes`, `signalAdapterIndexes`, `statusCanRevert`: final. `inputGates`: assigned once by `wireInputs`, documented." Chunk 6.11a check becomes: "every instance field is final except `inputGates`".

#### DES-15 — A `DelayFromActivatedTimer` gate that matches after its job has fired holds the match for ever

- **Severity:** MAJOR
- **Location:** Plan 2.2 (`onMatched`, as corrected for DES-9); Breakdown 2.2a, 2.2b
- **Found:** after the review, in a check of the corrected Plan 2.2 from first principles.
- **Problem:** `onMatched` held a match whenever the timer's `holdsMatch()` was true. For `DelayFromActivatedTimer` that is always, but its job fires once. A match that arrives after the job has fired has nothing to release it. This is reached whenever the release at T does not advance the step: a revertable child gate that is released, reverts and matches again never gives its parent the bit back; a failure handler that keeps the sequence running after the job failed it leaves the gate active with no job.
- **Evidence:** Traced on the Plan's sketches; no code exists for this yet. The semantics themselves are confirmed against the original: its job fails an unmatched gate at T, and `testDelayFromActivation` expects the job to stay scheduled after the gate has matched.
- **Fix:** A match is held only while the gate has a job pending: `onMatched` propagates unless `holdsMatch()` is true and `memory.hasJobHandle(gateIndex)` is true. One rule gives the right result for all three timers. `holdsMatch()` stays, because rules C4 and C5 use it as a static property. Plan 2.2 gains invariant 6 and a test; Breakdown 2.2a adds `hasJobHandle`, and 2.2b the test.

#### DES-16 — A timer and an output counter on one gate give a wrong count or lose the deadline

- **Severity:** MODERATE
- **Location:** Plan 2.2, 7.2, 7.10; Breakdown 7.10
- **Found:** in the same check as DES-15.
- **Problem:** A held match keeps the gate's matched flag set, so further matches inside the delay are not new matches: three events inside the delay reach an output counter as one. A `TimeoutTimer` is cancelled at the gate's first match, while the counter may still be waiting, which leaves the step with no deadline. The DSL already refuses `within` around a count on a composite (Plan 4.6); the circuit builder accepted the combination.
- **Evidence:** Traced on the Plan's sketches.
- **Fix:** New rule C6 in Plan 7.10: a gate has a timer or an output counter, not both. An input counter with a timer is accepted, and is how "at least N within T" is built. Breakdown 7.10 implements and tests it.

#### DES-17 — The `DelayFromActivatedTimer` window did not say whether it includes T

- **Severity:** MINOR
- **Location:** Plan 2.2; Breakdown 2.2b
- **Problem:** An event at exactly activation + T and the timer action are ordered by the engine, and the Plan did not say which wins. A test written at that instant would pass or fail by scheduling order.
- **Fix:** Plan 2.2 states that the window excludes T and that no test depends on the order; Breakdown 2.2b places every event strictly before or after T. The paragraph was later reworded (DES-49, item 1).

#### DES-18 — The circuit builder left index threading between steps to the caller, unchecked

- **Severity:** MAJOR
- **Location:** Plan 7.2, 7.3, 7.10; Breakdown 7.2, 7.3, 7.10
- **Found:** after the review, in a check of Plan 7.2 from first principles.
- **Problem:** Gate, adapter and counter indexes are numbered across a sequence. The builder took the three starting values in `builder(first...)` and returned the three end values through getters, and the caller carried them from one step's circuit to the next. Nothing checked the result. Two circuits both started at 0 share adapter slots, and an adapter bound to one filter is then reused for another, with no error. The builder's stated purpose is to remove hand-assigned indexes.
- **Evidence:** The numbering rules themselves were checked against `KiePackagesBuilder.buildStepGate` and `buildSequenceElement` on the fix commit and agree with it: absence gates first, then the tree with children before parents, adapters in traversal order.
- **Fix:** `Sequence.Builder.step(LogicCircuit.Builder)`: the sequence builder builds the circuits and does the numbering. `LogicCircuit.Builder.build(first...)` is added for it. New rule S4: the gate, adapter and counter indexes of a sequence's circuits are each exactly 0 to n-1. `KiePackagesBuilder` holds no index from 7.3.

#### DES-19 — `vetoGate` accepted a single filter only

- **Severity:** MODERATE
- **Location:** Plan 7.2, 7.10; Breakdown 7.2, 7.10
- **Problem:** In the engine a veto is any gate whose output is `VetoSignalProcessor`. The builder could express only an AND gate over one filter, and from 7.9 the builder is the only way to build a circuit, so a veto over several filters would have become unreachable. Rule C3 already named a timer on a veto gate, which that API could not express.
- **Fix:** `vetoGate(GateSpec)` builds a veto tree; `vetoGate(InputSpec)` is shorthand for a tree of one AND gate, with the same numbering as before. C1, C3 and C5 are restated for veto trees: C5 now covers every gate whose output is `VetoSignalProcessor`. C3 has since been withdrawn (DES-46): a `TimeoutTimer` is accepted on any gate, veto trees included.

#### DES-20 — The builder reordered the inputs of a custom-function gate

- **Severity:** MODERATE
- **Location:** Plan 7.2; Breakdown 7.2
- **Problem:** Direct filter inputs take the low bits and child gates the high bits (Plan 2.4), whatever the order of the `input` calls. For AND, OR and the other built-in functions that is invisible. A custom `LongBiPredicate` reads the mask, so its author would get bits other than the ones written.
- **Fix:** On a gate created with `gate(LongBiPredicate)`, `input(InputSpec)` after `input(GateSpec)` throws at the call, and the builder never reorders a custom gate's inputs.

#### DES-21 — Building twice, and one spec in two builders, were undefined

- **Severity:** MINOR
- **Location:** Plan 7.2, 7.3, 7.8, 7.10; Breakdown 7.2, 7.3, 7.10
- **Fix:** `build` may be called once on a circuit builder and once on a sequence builder; a spec is built once, and rule C1 rejects one built earlier. These throw `IllegalStateException`.

#### DES-22 — A root sequence with an output slot is never cleared

- **Severity:** MODERATE
- **Location:** Plan 3.7, 4.5, 7.10 (S2); Breakdown 3.7a, 7.10
- **Found:** after the review, in a check of Plan 3.7 from first principles.
- **Problem:** An output slot is in the owned slots of the parent of its sequence, not of the sequence itself, so that a result survives the child's passes. Nothing rejected an `outputSlot` on the root, which has no parent: no `clearData` ever clears that slot. A left-tuple update stops and starts the sequencer on the same memory, and the first `onEnd` of the new run reads the value the previous run wrote. A veto restart of the root does the same.
- **Evidence:** PR `SequenceNode.java:542-548` (`doLeftUpdates`: `stop`, then `start` on the same `SequencerMemory`). Rule S2 checked "every `outputSlot` below" the root only.
- **Fix:** The root has no output slot: `Sequencer`'s constructor throws `IllegalArgumentException` (Plan 3.7, invariant 5; Breakdown 3.7a step 9 and its test). S2 gains the same clause for a sequence built with `filters(...)`.

#### DES-23 — The event history outlived its last reader, and its lifetime was not stated

- **Severity:** MODERATE
- **Location:** Plan 3.1, 3.5, 3.7, 4.5; Breakdown 3.7a, 3.7b
- **Found:** after the review, in a check of Plan 3.7 from first principles.
- **Problem:** The history was cleared by `clearData` only, which runs at a start, a loop pass and a veto restart. After the last pass of a sequence, and after an abort or a failure in the middle of a pass, the array kept that pass's fact handles until the sequence was next started or its left tuple was deleted, although nothing reads the history after the last `onEnd`. Plan 3.7 said "no fact is retained". For a long-lived left tuple that is a full pass of events (a thousand for `atLeast(1000)`) held per tuple. The Plan also did not say whether a history may be read outside `onEnd`, so a test could be written either way.
- **Evidence:** No leak across left tuples: the memory is reachable from the left tuple only (PR `SequenceNode.java:568` clears the context object on delete).
- **Fix:** `SequenceMemory.clearHistory()`, called from `clearData`, `Sequence.complete` and `Sequence.abort`. The history is valid during a pass only (in `onEnd`, in the loop predicate, and in an action step of the same sequence); the tests read it inside `onEnd`. The array grows to the longest pass and is not shrunk. Plan 3.7 ("Clear", invariant 6), with a pointer in 3.1, 3.5 and 4.5; Breakdown 3.7a steps 2 and 8.

#### DES-24 — In the DSL only the consequence can read an aggregate's result

- **Severity:** MINOR
- **Location:** Plan 4.6; Breakdown 4.6e
- **Found:** after the review, in a check of Plan 3.7 from first principles.
- **Problem:** `SequenceContext.getOutput()` is the slot of the callback's own sequence. A parent's `action` or `loop` callback, and the callback of an aggregate that encloses another, are given their own sequence's memory and cannot name a child's slot. In the engine the result is in place before the parent's next step is activated and any code can read the slot from the shared list; the DSL had no form for it and did not say so.
- **Fix:** Listed under "Engine-API only, no DSL surface in this plan" in Plan 4.6, with a test in Breakdown 4.6e that the call throws and the consequence still gets the result; superseded by DES-40, which adds `SequenceContext.get(Variable)`, removes the list entry and changes the test to read the result.

#### DES-25 — A guard step directly before a sub-sequence, an aggregate or an action was not specified

- **Severity:** MODERATE
- **Location:** Plan 4.6; Breakdown 4.6a, 4.6d, 4.6e
- **Found:** after the review, in a check of Plan 3.7 from first principles.
- **Problem:** `sequence(a, absent(x), aggregate(...))` passes the checks of `ViewPatternBuilder`, because an aggregate has a positive trigger. A guard is built into the circuit of the step after it, and these three steps have no circuit: the absence loop of `KiePackagesBuilder` hands the step to `buildStepGate`, which throws `UnsupportedOperationException` with a message about nesting in a gate; a `oneOf` or `noneOrAll` guard is first folded with the step into one `and(...)`, with the same end. The form cannot be supported either: a veto of a parent is not reachable by an event while a child runs (Plan 4.1).
- **Evidence:** PR `ViewPatternBuilder.java:377-446` (`rewriteRevertingGateSteps`), PR `KiePackagesBuilder.java:580-654` (the absence loop).
- **Fix:** A guard-placement rule in `sequenceSteps`: a guard directly followed by one of the three items is rejected with `IllegalArgumentException` (Plan 4.6, invariant 6). Breakdown 4.6a adds the check, 4.6d and 4.6e extend it, and each has a placement test.

#### DES-26 — The history invariant did not say which events are recorded

- **Severity:** MINOR
- **Location:** Plan 3.7; Breakdown 3.7a
- **Found:** after the review, in a check of Plan 3.7 from first principles.
- **Problem:** The place of the append, in `SignalAdapter.receive` between `setData` and `consume`, is exact, so the code is determined. Invariant 2 said "the events of the current pass", which does not say what a test should expect: the append is per adapter call, so an event that passes two filters of the active step is recorded twice; the inputs of a veto tree that has not fired yet are recorded; so are events whose gate later reverts, and events that arrive while a delay timer holds a match. The original appended in the same place.
- **Evidence:** orig `SignalAdapter.java` (`receive`: `getEvents().add(factHandle)` before `consume`).
- **Fix:** Invariant 2 states the rule as one entry per `receive` call and lists the cases. Breakdown 3.7a adds a test of one event over two filters. The inputs of a veto tree are no longer recorded (DES-61).

#### DES-27 — The DSL's callback wrapper was allocated on every call

- **Severity:** MODERATE
- **Location:** Plan 4.6, 6.11; Breakdown 4.6b, 4.6d, 4.6e
- **Found:** after the review, in a check of Plan 3.7 from first principles.
- **Problem:** Each adapted callback created a `SequenceContextImpl`. Plan 4.6 called that "per pass or per activation, never per signal". A pass of a one-step loop ends on every signal, so `aggregate(r, f, a).loop(...)` allocated two objects per signal, one for `onEnd` and one for the predicate. The zero-allocation test is hand-wired and would not have seen it.
- **Fix:** One context object per left tuple and sequence: `SequenceMemory` gets an `Object context` field with `getContext()` and `setContext(Object)`, which the engine neither reads nor clears, and `SequenceContextImpl.of(SequenceMemory)` creates the object on first use and returns the same one afterwards (Plan 4.6, invariant 7). Breakdown 4.6b adds the field, the method and the test; 4.6d and 4.6e use the method.

#### DES-28 — Four smaller gaps in the history and slot rules

- **Severity:** MINOR
- **Location:** Plan 3.7, 4.5, 4.6; Breakdown 3.7a, 4.6e
- **Found:** after the review, in a check of Plan 3.7 from first principles.
- **Problem:**
  1. `clearData` was described as nulling `history[0 .. historySize)`. Written with `Arrays.fill`, as Plan 3.1 writes the stack, it throws `NullPointerException` on the null array of every sequence that does not record.
  2. A veto restart of an aggregated child clears the history but not the output slot, which the parent owns, nor the count, which only `Sequence.start` resets. The two agree, and neither was stated or tested.
  3. Plan 4.5 said a sequence clears only its own slots. A filter used by a parent and by its child is one slot, and the child's start clears what the parent's step wrote. The DSL cannot produce that; a hand-wired node can, and the test of Plan 4.3 does.
  4. The events matched inside a sub-sequence nested in an aggregate are not in the aggregate's history. That is the original's behaviour (its `SequenceStep.deactivate` removed the child's events from the stream), and the DSL did not say it.
- **Evidence:** orig `SequenceStep.java` (`deactivate`: `resetHeadByOffset`).
- **Fix:** 1: `clearHistory()` tests `historySize != 0` first (Plan 3.7, Breakdown 3.7a step 2). 2: invariant 3 of Plan 3.7 and a test in Breakdown 3.7a; both were changed again by DES-30, under which a veto restart clears the output slot and the count. 3: a paragraph in Plan 4.5. 4: Plan 3.7 ("Storage"), the comment on `getHistoryEvent` in Plan 4.6, and tests in Breakdown 3.7a and 4.6e.

#### DES-29 — The loop examples and tests count one pass too few

- **Severity:** MAJOR
- **Location:** Plan 3.3, 7.3 (example), 4.6; Breakdown 3.3b, 3.5, 3.4, 3.2, 4.6b
- **Found:** after the review, in a check of Plan 3.1 to 3.9 from first principles.
- **Problem:** `LoopController.end` tests the predicate and then increments the count, the original's order. The predicate of pass *k* therefore sees *k* - 1, and `count < 3` makes four passes. Plan 3.3 said it makes three, Breakdown 3.3b tested "`count < 3` makes three passes", the benchmark compared `count < 100` with 100 repetitions, and the builder example of Plan 7.3 was commented "three passes". Breakdown 3.7b (`count < 2`, three passes) agreed with the code, so the Breakdown contradicted itself and chunk 3.3b could not pass as written. The Plan also did not say what `getCount()` returns in `onEnd`, in the predicate and after the loop.
- **Evidence:** orig `PhreakSequencerSequenceLoopTest` and `PhreakSequencerSubsequenceLoopTest` use `m.getCount() < 2` and assert counts of 1, 2 and 3 over three passes, and 3 after the loop has ended.
- **Fix:** The code and the original's order are kept. Plan 3.3 states that `count < n - 1` makes `n` passes and gains a table of what `getCount()` returns at each point; the Plan 7.3 example becomes `< 2`. Breakdown 3.3b tests `< 2` (three passes) and `< 3` (four), the values the predicate sees and the value after the loop, and its benchmark uses `< 99`; 3.5 asserts the count seen by `onEnd`; 3.4 and 3.2 name the predicate of their three-pass tests. Plan 4.6 and Breakdown 4.6b, which paired `getCount() < 3` with three passes, are corrected with the DSL work: the comment on `SequenceContext.getCount()` points at the table of Plan 3.3, and Breakdown 4.6b and 4.6e use `< 2` for three passes. The DSL predicate is not adapted; it has the engine's semantics. The last point is reversed by DES-66: the engine keeps the count, and the DSL shows the 1-based pass number, `getPass()`.

#### DES-30 — A veto in a later pass of a loop was a new activation for the deadline and a retry of one pass for the count

- **Severity:** MODERATE
- **Location:** Plan 3.3, 3.4, 3.5, 3.7, 4.1, 4.5; Breakdown 3.3a, 3.3b, 3.4, 3.7a, 4.1
- **Found:** after the review, in a check of Plan 3.1 to 3.9 from first principles.
- **Problem:** A veto calls `restart`. Under a composite of loop and deadline that armed a full new deadline, while the count, reset only in `Sequence.start`, kept the passes already made, and a child's output slot kept their result. A veto in pass two of three then left two passes to make under a deadline sized for three, and the total time could exceed the deadline that is said to cover the whole loop. The tests vetoed in pass one only, where the two readings agree. DES-28 item 2 had recorded the count and the output slot as surviving a veto.
- **Evidence:** Traced on the Plan's sketches (`CompositeController.restart`, `DefaultController.restart`). The original has no veto.
- **Fix:** A veto discards the whole activation. `DefaultController.restart` sets the count to 0 before `clearData()`, and calls `setOutput(null)` on a sequence that has an output slot; the deadline is armed afresh, as before; `onStart` is still not called (reversed by DES-59: `onStart` runs once per attempt, and what the veto discards is named the attempt). Plan 3.3 ("A veto discards the whole activation"), 3.4, 3.7 ("Clear", invariant 3), 4.1 and 4.5. Breakdown 3.3b adds the count line and a test of a veto in pass two; 3.4 tests the count and the deadline's due time; 3.7a adds the output line and changes its veto test to expect a null output and a count of 0.

#### DES-31 — A failure handler could not tell which failure it was given

- **Severity:** MODERATE
- **Location:** Plan 2.1, 2.2, 3.1, 3.8, 3.9, 4.2; Breakdown 2.1a, 2.2b, 3.1b, 3.8, 3.2, 3.9
- **Found:** after the review, in a check of Plan 3.1 to 3.9 from first principles.
- **Problem:** `Sequence.fail` hands a failure to the current step's handler. A whole-sequence deadline reaches the handler of whichever step is current when it expires, with the same arguments as that step's own timeout. A handler written to restart its step on a timeout would also restart on the sequence's deadline; a restart arms a new deadline, so the deadline would never end the sequence. The Plan also did not say that the handler of a `SequenceStep` is reached by its own sequence's deadline only.
- **Evidence:** Traced on the Plan's sketches. In the original one site reached the handler, so the question did not arise.
- **Fix:** The handler receives the cause: `StepFailureHandler.onFail(Step step, int cause, SequenceMemory memory, ValueResolver vr)`, `Step.onFail(int cause, SequenceMemory, ValueResolver)` and `Sequence.fail(SequenceMemory, int cause, ValueResolver)`, with the constants `DEADLINE`, `STEP_TIMEOUT`, `DELAY` and `COUNTER` on `Sequence`. Plan 3.9 has the table of sites and causes. The constants and the parameter are added by Breakdown 2.1a, which writes the first new call site; 2.2b passes `STEP_TIMEOUT` and `DELAY` by the job's kind; 3.8 passes the cause to the handler; 3.9 asserts the cause at each site, and adds a test of one handler called with `STEP_TIMEOUT` and then `DEADLINE` and a test of a parent's deadline reaching the `SequenceStep`'s handler. The `int` constants are replaced by an enum, and the handler is also given the source of the failure (DES-64).

#### DES-32 — What a handler that keeps the sequence running leaves behind was stated for timers only, and named an action that has no API

- **Severity:** MINOR
- **Location:** Plan 3.9 (invariant 3), 4.2; Breakdown 3.9
- **Found:** after the review, in a check of Plan 3.1 to 3.9 from first principles.
- **Problem:**
  1. Plan 4.2 said the bit a counter set in its gate is not cleared "because the sequence ends first". That holds for the default handler only. With a handler that does nothing, an `exactly(2)` counter that receives a third event stops matching, but its bit stays in the gate, and the step can still complete on a count the counter rejected.
  2. Invariant 3 said such a handler must "re-arm the timer itself". `TimeoutController.arm` and `LogicGate.schedule` are package-private, and a handler holds neither the controller nor the gate.
- **Fix:** Invariant 3 lists what is left behind for each cause, says a handler has two actions (`Sequencer.stop`, `Sequence.restart`), and requires a restart after a counter failure that is not stopped. Plan 4.2 is corrected. Breakdown 3.9 adds a test of the counter site with a handler that does nothing.

#### DES-33 — The ports of the original's sub-sequence tests had no translation for the stack, and one was described against the original

- **Severity:** MODERATE
- **Location:** Plan 3.1, 3.2, 3.9, Test Strategy; Breakdown 3.2, 3.9
- **Found:** after the review, in a check of Plan 3.1 to 3.9 from first principles.
- **Problem:** The original's tests read an `ArrayList` stack (`stack.get(0)`, `stack.get(1)`, `stack.isEmpty()`) and `sequencerMemory.getCurrentStep()`, which was the step of the sequence on top of the stack. The interface here has no indexed access; the helper `getCurrentStep` reports the root's step from Breakdown 3.1a on, which is wrong for a test that follows a child through steps 0, 1, 0; and the stack is not empty after the root completes (Plan 3.1, invariant 2). The helper's class was not in the Files of chunk 3.2 or 3.9, so the chunk could not be done as written. Separately, Plan 3.9 and Breakdown 3.9 said the original left the parent running after a child's deadline and that those assertions change.
- **Evidence:** orig `PhreakSequencerSubsequenceTimerTest` (`testSubSequenceFailSeq1`, `testSubSequenceFailSeq2`: `getCurrentStep() == -1` and `stack.isEmpty()` after the deadline); orig `AbstractStep.FailStackFailureHandler.onFail` calls `sequencer.stop`.
- **Fix:** Plan 3.2 gains a translation table and a second helper, `getCurrentSequenceStep`; Breakdown 3.2 adds the helper, lists its class in Files and ports by the table; 3.9 uses both. Plan 3.9, the Test Strategy table and Breakdown 3.9 say that the failure assertions hold unchanged and that the one changed assertion is the stack depth after completion.

#### DES-34 — `CompositeController` accepted two shapes that drop a deadline without a sign

- **Severity:** MINOR
- **Location:** Plan 3.4; Breakdown 3.4
- **Found:** after the review, in a check of Plan 3.1 to 3.9 from first principles.
- **Problem:** A sequence memory has one whole-sequence job handle, and `TimeoutController.arm` begins by cancelling it. With two modifiers the second cancelled the job of the first; with a `TimeoutController` as primary, its own `start` armed again and cancelled the modifier's job. The table allowed "zero or more" modifiers.
- **Fix:** The constructor throws `IllegalArgumentException` unless there is exactly one modifier and the primary is not a `TimeoutController`. The parameter stays an array. Breakdown 3.4 adds the check and its test.

#### DES-35 — Three smaller gaps in the stack and callback rules

- **Severity:** MINOR
- **Location:** Plan 3.1, 3.5; Breakdown 3.1a, 3.5
- **Found:** after the review, in a check of Plan 3.1 to 3.9 from first principles.
- **Problem:**
  1. The stack was sketched as a field initialiser that reads `sequencer`, which the constructor assigns later: it throws `NullPointerException`.
  2. `getCurrentSequence()` was `stack[depth - 1]`, which throws at depth 0, the state after every `stop` and every default `fail`. The original returned null there.
  3. Nothing said what holds after `onStart`, `onEnd`, a loop predicate, an action or a failure handler throws. An `onEnd` that throws in a child leaves the child at `steps.length`, on the stack, with its deadline scheduled, and `fail` returns at once for a finished memory.
- **Evidence:** PR `SequencerMemoryImpl.java:59-68` (the constructor assigns `sequencer`); orig `Sequencer.next` tests `getCurrentSequence()` for null.
- **Fix:** 1 and 2: Plan 3.1 and Breakdown 3.1a step 2, with an assertion in the 3.1a tests. 3: Plan 3.1 ("A callback that throws") states that the exception propagates, that the memory is unspecified until `Sequencer.stop`, and that `stop` is safe in every such state; Breakdown 3.5 adds the test.

#### DES-36 — `action(f)` inside a gate or an `absent` fails at the DSL call, before the check that was to reject it

- **Severity:** MAJOR
- **Location:** Plan 4.6 (view items); Breakdown 4.6d
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** `ActionViewItem.getVariables()` is an empty array, and `ViewItem.getFirstVariable()` defaults to `getVariables()[0]`. The constructors of `CombinedExprViewItem` and `ExistentialExprViewItem` call it on every expression, so `and(a, action(f))`, `oneOf(a, action(f))` and `absent(action(f))` throw `ArrayIndexOutOfBoundsException` when the item is constructed. The Plan said such a form is rejected by `buildStepGate` with `UnsupportedOperationException`, and Breakdown 4.6d tested that; neither is reached.
- **Evidence:** PR `ViewItem.java` (`getFirstVariable`), PR `CombinedExprViewItem.java:31, 66-76` (`getCombinedVariable`), PR `ExistentialExprViewItem.java:30`.
- **Fix:** `ActionViewItem.getFirstVariable()` returns null (Plan 4.6, "View items"). Breakdown 4.6d step 1 adds the override, with a test that the four calls can be made and that the rule is then rejected by the check of DES-38.

#### DES-37 — The four new items could be used outside a sequence, where they fail a cast or are built as something else

- **Severity:** MAJOR
- **Location:** Plan 4.6 (Conditions, `ViewPatternBuilder`); Breakdown 4.6a, 4.6c, 4.6d, 4.6e
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** `ActionConditionImpl.getType()` returns `Condition.Type.SEQUENCE`, on the ground that an action never leaves a sequence's step list. Nothing kept it there. The new items are `ViewItem`s, so `rule(..).build(action(f), ...)`, a rule-level `and(p, action(f))` and `not(action(f))` compile, and `ruleItem2Condition`, the public converter, converted them wherever they stood. In `conditionToElement` the action then reaches `case SEQUENCE`, which casts to `SequenceConditionImpl`, and throws `ClassCastException`. The other three leak the same way: a count over a pattern has the delegated type `PATTERN` and fails the cast of `case PATTERN`; a `subsequence(...)` is built as a root sequence; an `aggregate(...)` is built as a plain sequence, without its history, its output slot or its callback, and with no error.
- **Evidence:** Every reader of `Condition.Type` in `drools-canonical-model` and `drools-model-compiler` was read. All are in PR `KiePackagesBuilder.java`: 503 (`isComposite`), 507-553 (the switch; the casts are at 511 and 540), 580, 630 and 694 (`NOT`/`NOR`), 595 (`PATTERN`, absent children), 753-755 and 818-826 (`buildStepGate`, `predicateFor`), 932, 1617-1624. Inside a step list each is false for an action or is preceded by the class test the Plan requires; 540 is the one that misbehaves. `ViewPatternBuilder` compares the types of view items only. No switch is exhaustive, so a new constant would also be safe, but it would only turn the action's exception into the `UnsupportedOperationException` at 554 and would not help the other three forms.
- **Fix:** `SEQUENCE` is kept. The four items are converted only beneath `sequenceSteps`: `ruleItem2Condition` delegates to `toCondition(item, boolean inSequence)` with false, `sequenceSteps` and every recursion below it pass true, and each of the four branches throws `IllegalArgumentException` when the flag is false (Plan 4.6, invariant 8). Breakdown 4.6a adds the method; each of 4.6a, 4.6c, 4.6d and 4.6e adds its branch and a test.

#### DES-38 — A new form beneath a gate was rejected by accident, by the wrong exception, or not at all

- **Severity:** MAJOR
- **Location:** Plan 4.6 (placement table, `ViewPatternBuilder`); Breakdown 4.6a, 4.6c, 4.6d, 4.6e
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** The placement table says a sub-sequence, an aggregate and an action may not be inside `and`, `or`, `oneOf`, `noneOrAll`, `within`, `count` or `absent`, and named `buildStepGate` as what rejects them. What happened depended on the form. `and(action(f), action(g))` has no positive trigger, so `flattenNonPositiveAndSteps` replaced it with two top-level action steps and the sequence was accepted. `oneOf(x, y)` followed by `action(f)` was rejected by the rewrite with a message about consecutive guard steps. `absent(subsequence(...))` was rejected by the absence loop with a message about simple patterns. The guard-placement rule added for DES-25 covers a guard directly followed by one of the three, and is right to run on the flattened steps; it does not cover a form nested in a gate.
- **Evidence:** PR `ViewPatternBuilder.java:448-466` (`flattenNonPositiveAndSteps`), 415-429 (the rewrite's message), PR `KiePackagesBuilder.java:594-598`.
- **Fix:** `sequenceSteps` gets a structural check on the steps as written, before the flatten: one of the three items found anywhere beneath a combined, existential, timed or counted item is rejected with `IllegalArgumentException`. The order of work in `sequenceSteps` is stated: structural checks on the raw steps, flatten, guard placement on the flattened steps, rewrite, the existing checks, conversion. The placement table gains the columns "Directly after a guard" and "Outside `sequence(...)`", and every "no" names what rejects it. `buildStepGate`'s exception stays as a defensive check. Plan 4.6 also records what the guard rule leaves inexpressible ("no `x` between `a` and the start of a sub-sequence") and what opening it would need. Breakdown 4.6a adds the walk and each later chunk extends it, with tests.

#### DES-39 — `count` over a composite that contains `oneOf` or `noneOrAll` was accepted and never completes

- **Severity:** MAJOR
- **Location:** Plan 4.6 (placement table); Breakdown 4.6c
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** A counted composite completes its step when its gate has matched *n* times. A gate matches again only because `resetPrior` clears its memory when it propagates, and that is skipped for a revertable gate; a gate is revertable when it is, or contains, an XOR or XNOR gate. `count(exactly(2), and(noneOrAll(a, b), c))` and `count(atLeast(2), oneOf(a, b))` therefore build a step whose counter stops at 1: the rule never fires and nothing reports it.
- **Evidence:** PR `LogicGate.java:117` (a match propagates only when the gate was not matched), 164-172 (`resetPrior`: no reset when `statusCanRevert`), PR `KiePackagesBuilder.java:791-797` (revertable when any child is).
- **Fix:** In the DSL, `count(...)` over a composite that is, or contains, `oneOf` or `noneOrAll` is rejected in `sequenceSteps` with `IllegalArgumentException` (Plan 4.6, invariant 9; Breakdown 4.6c step 4 and a test). No engine rule is added: on a hand-built circuit an output counter on a revertable gate counts match, revert, match cycles, which stays available. The rejection stands; the reason given here, and "no engine rule", are corrected by DES-62.

#### DES-40 — A DSL callback could not read a matched fact

- **Severity:** MODERATE
- **Location:** Plan 4.6 (`SequenceContext`); Breakdown 4.6b, 4.6d, 4.6e
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** The engine's callbacks are given the `SequenceMemory`, which reaches every slot of the node. `SequenceContext` exposed the pass count, the history of a recording sequence and that sequence's own output. A loop predicate or an action of a plain sequence could therefore read nothing but `getCount()`: "repeat until an event with this property" and "act on the fact just matched" could not be written. An enclosing aggregate could not read an inner aggregate's result, and a parent's action could not read a child's (DES-24, which recorded that as engine-API only).
- **Fix:** `<T> T get(Variable<T> variable)` on `SequenceContext`: the fact bound to a pattern variable of the same `sequence(...)`, or an aggregate's result; null when not matched in the current pass; `IllegalArgumentException` for a variable the sequence does not bind. `SequenceNodeBuild` holds one variable-to-`{slot, kind}` map per `sequence(...)`, filled where `bindVariable` and `bindOutput` are called; each adapted callback captures it and passes it to `SequenceContextImpl.of(m, bindings, outputType)`, and it is read only at run time (Plan 4.6, invariant 10). The entry is removed from the engine-API-only list. Breakdown 4.6b adds the method and the map, and 4.6b, 4.6d and 4.6e each test it. What `get` returns and what it cannot read are stated more exactly by DES-60.

#### DES-41 — A deadline on a child sequence was left out of the DSL though the engine has it

- **Severity:** MODERATE
- **Location:** Plan 4.6; Breakdown 4.6a, 4.6b, 4.6e
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** Plan 4.6 gave `subsequence(...)` and `aggregate(...)` no `completeWithin`, applied `.completeWithin` to the root only, and rejected `within(d, subsequence(...))`. The engine builds and tests a `TimeoutController` on a child (Plan 3.4, 3.9: armed at each activation of the child, covering its whole loop, and stopping the whole stack through the default handler). No defect was recorded against it, so the DSL closed a capability for no stated reason.
- **Fix:** `completeWithin(Duration)` on `SubsequenceViewItem` and `AggregateViewItem`; the nested `SequenceConditionImpl` carries the deadline and `buildSequence` applies it at any level. `within(d, subsequence(...))` stays rejected, with a message that points at `completeWithin`. Breakdown 4.6a adds the method and three tests of a child deadline, 4.6b a looping child under a deadline, 4.6e the aggregate's.

#### DES-42 — `absent(count(c, pattern))` failed a cast, and the engine can build it

- **Severity:** MODERATE
- **Location:** Plan 4.6 (placement table, `KiePackagesBuilder`); Breakdown 4.6c
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** The table said a count may not be inside `absent`, and nothing rejected it. `absent` takes any view item; a `CountConditionImpl` over a pattern reports the pattern's type, passes the absence loop's test that every child is a `PATTERN`, and fails the cast to `PatternImpl` on the next line with `ClassCastException`. The form has a clear meaning, a veto that tolerates *n* - 1 occurrences, and the circuit builder expresses it as an input counter on a veto gate.
- **Evidence:** PR `KiePackagesBuilder.java:594-605`. Plan 7.2: `vetoGate(InputSpec)`, `InputSpec.counter(LongPredicate)`; no rule of Plan 7.10 excludes an input counter from a veto tree.
- **Fix:** Supported. The absence loop unwraps a `CountConditionImpl` over a `PatternImpl` and adds `.vetoGate(filter(i).counter(constraint))`; a count over a composite inside `absent` stays rejected. Plan 4.6 ("`absent(count(c, pattern))` is supported", the `KiePackagesBuilder` list); Breakdown 4.6c step 6 and the test "tolerate n-1 occurrences". What each constraint means in that position, and that the tolerated events are not recorded, are added by DES-61.

#### DES-43 — `CountConditionImpl.getSubConditions()` was specified by a comparison that does not hold, and the output slots were numbered by a count it changes

- **Severity:** MODERATE
- **Location:** Plan 4.6 (Conditions, `SequenceNodeBuild`); Breakdown 4.6c, 4.6e
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:** The Plan said the three methods delegate to the inner condition "as `TimedConditionImpl`'s do". `TimedConditionImpl.getSubConditions()` returns the inner condition in a one-element list; it does not delegate. Two readings were possible. The first output slot was "the number of `PATTERN` conditions" of the root condition: a wrapper over a pattern reports `PATTERN` and, under the list reading, also has the pattern as its sub-condition, so a walk that counts by type counts the pattern twice. The slots stay distinct, but two implementations give different slot numbers and a test of the number fails for one of them.
- **Evidence:** PR `TimedConditionImpl.java:51-58`.
- **Fix:** `getSubConditions()` returns `Collections.singletonList(inner)`, stated outright; the first output slot is the number of `PatternImpl` instances reachable through `getSubConditions()`. Plan 4.6; Breakdown 4.6c step 2, 4.6e step 4.

#### DES-44 — Smaller gaps in Plan 4.6 and Breakdown 4.6a to 4.6e

- **Severity:** MINOR
- **Location:** Plan 4.6; Breakdown 4.6a, 4.6b, 4.6c, 4.6d, 4.6e
- **Found:** after the review, in a check of Plan 4.6 from first principles.
- **Problem:**
  1. The columns "Inside `within(...)`" and "Inside `count(...)`" did not say whether they mean the argument itself or any depth. The checks look at the argument only, and the engine accepts the deeper cases (rule C6 is per gate).
  2. Nothing said where `bindOutput` is called; `SequenceScope.hasVariables()` is false when a rule binds only an aggregate's result, so the consequence would not be given its reference; whether `result` and `onEnd` may be null was open; `setOutput` accepted a value of any type for a typed result variable.
  3. `getHistoryEvent` was bounded by "outside `0 .. getHistorySize()`", which does not say which end is included, and the array it reads is null until the first event.
  4. Breakdown 4.6b listed `SRC_CM/view/SequenceViewItem.java`. There is no such file: `SequenceViewItem` is a nested class of `PatternDSL`, so the chunk edits `PatternDSL.java` and the parallelism map missed that 4.6b and 4.6c share it. The tests wrote `within(1, SECONDS, ...)`; the only overload takes a `Duration`. No chunk owned the rejection of `count` over an action or an aggregate, because 4.6c may be implemented before either exists.
  5. Three user-visible meanings were not stated: a sub-sequence is a restart scope for a veto inside it; a count that stops matching fails the sequence where a `oneOf` over-match restarts it; a callback runs during propagation, not on the agenda.
  6. `matchesOnActivation` for a count was "that of the step it wraps", which is wrong for a counter that does not accept a count of 1.
- **Evidence:** PR `PatternDSL.java:1783` (`SequenceViewItem`), 1943 (`within(Duration, SequenceStep)`); PR `SequenceScope.java:54`; PR `Argument.java:23` (`getType()`, inherited by `Variable`).
- **Fix:** 1: the columns are headed "Directly inside", with a sentence and two accepted examples. 2: `buildSequence` calls `bindOutput` when it assigns the slot; `hasVariables()` covers outputs; both arguments are required; `setOutput` checks the value against `result.getType()` and throws `IllegalArgumentException`, null allowed. 3: `i < 0 || i >= getHistorySize()`, tested before the array is read. 4: the Files line names `PatternDSL.java` and the map is regenerated; the tests use `Duration.ofSeconds(1)`; `count(...)` accepts a pattern or a composite other than `absent` and rejects everything else, so it needs no change when a later form is added. 5: Plan 4.6, "What the forms mean to a rule author" and "When a callback runs", with tests in Breakdown 4.6a, 4.6c and 4.6d. 6: false for every count; with DES-39 a counted composite cannot match without an event.

#### DES-45 — A queued timer action acted for a job that had been cancelled or replaced inside the same step

- **Severity:** MODERATE
- **Location:** Plan 2.2 (timer action, `schedule`, invariants); Breakdown 2.2a, 2.2b
- **Found:** after the review, in an independent read of the corrected Plan 2.2.
- **Problem:** A job that has fired has queued its action, and cancelling the job does not remove the action (BUG-2). `stepEpoch` stops such an action only when the step has changed. Two cases cancel or replace a job and leave the step as it is. (a) A revertable gate with a `DelayFromMatchTimer` matches, its job fires and the action is queued; before the action runs, the gate reverts and matches again, and `schedule` stores a second job's handle. The first action passes the epoch check, clears the second job's handle and releases the match at once; the second job stays scheduled and `failed` can no longer cancel it, so invariant 2 does not hold and `hasJobHandle` is false for a pending job. (b) A `TimeoutTimer` gate that is not the step's root matches after its job has fired: the action finds the same epoch and, for a gate that is not revertable, a cleared flag, and fails a sequence whose gate met its deadline. Case (b) was known and was closed by restricting where the timer may be placed (rule C3).
- **Evidence:** Traced on the Plan's sketches and the fix commit's `SequenceMemory` (`setJobHandle(int, JobHandle)`, `cancelJobHandle`, `clearJobHandle`). The action is queued and not run at once only while rules are firing (`ReteEvaluator.addTimerAction`, `DefaultAgenda.executeTask`), so the window is narrow. The handle set, cancel and clear sites were each read: no other path leaves `hasJobHandle` false for a pending job or true for one that will not act.
- **Fix:** The timer action acts only for the gate's current job. `schedule` calls `ctx.setJobHandle(handle)` after storing the handle; `SequenceMemory` gets `getJobHandle(int gateIndex)`; `LogicGateTimerAction.execute` returns unless that handle is its context's, after the epoch and validity check and before `clearJobHandle`. Plan 2.2 states the order and why, and gains invariant 7. Breakdown 2.2a adds the accessor, the check and a test for case (b); 2.2b adds the test for case (a).

#### DES-46 — Rule C3 closed a capability of the original for a defect that DES-45 removes

- **Severity:** MODERATE
- **Location:** Plan 2.2 ("Constraint on `TimeoutTimer` placement"), 4.6, 7.8, 7.9, 7.10 (rule C3); Breakdown 2.2a, 7.9, 7.10
- **Found:** after the review, in an independent read of the corrected Plan 2.2.
- **Problem:** Rule C3 allowed a `TimeoutTimer` on the main root gate only, and Plan 7.9 deleted the one test of the timer on a child gate. The reason given was case (b) of DES-45. The original placed a timer on any gate, and with DES-45 applied the case no longer exists.
- **Evidence:** With the current-job check in place, a `TimeoutTimer` was traced on a child gate under a parent AND with another input, revertable and not, and on the root and a child gate of a veto tree, through: match before T (the job is cancelled; the parent's bit is set, or the veto restarts and the new activation schedules a new job); no match by T (the sequence fails with `STEP_TIMEOUT`); job fired and action queued, then match (the action is not for the current job and returns); restart and deactivation (`failed` cancels; a queued action is stale by epoch). One case needed a decision and not a fix: a revertable child that matches, reverts and does not match again leaves the step waiting with no deadline. That is the timer's defined meaning, "the gate matches within T of its activation", which it did; a reverted gate with no timer is in the same state, and re-arming would need a choice between a full T and the remainder that nothing in the original settles.
- **Fix:** C3 is withdrawn; its row stays in Plan 7.10 so that C4 to C6 keep their numbers. Plan 2.2 replaces the placement constraint with "A `TimeoutTimer` may be on any gate", which states the behaviour on the root, on a child gate and in a veto tree, and that the timer is not re-armed on reversion. Plan 7.9 and Breakdown 7.9 delete no test. Breakdown 2.2a adds tests of the timer on a child gate (no match; match then reversion) and on a veto gate; Breakdown 7.10 turns the C3 rejection tests into tests that the builder accepts those circuits. Plan 4.6 lists the placement as engine-API only; the example message of Plan 7.8 is now one of C6. The decision not to re-arm on reversion was checked again and holds; two additions follow (DES-65).

#### DES-47 — What a `DelayFromMatchTimer` job does when its gate is no longer matched was stated in the sketch only

- **Severity:** MINOR
- **Location:** Plan 2.2 (semantics table); Breakdown 2.2b
- **Found:** after the review, in an independent read of the corrected Plan 2.2.
- **Problem:** The semantics table gave "propagate" for a `DelayFromMatchTimer` job. The timer action fails the sequence for any `DELAY` job whose gate is not matched, so a revertable gate that matches, reverts and has not matched again when the job fires fails the sequence. The table and the sketch disagreed, and no test fixed either reading.
- **Evidence:** Traced on the Plan's `execute` sketch: the job scheduled at the first match is not cancelled by the reversion, and finds the flag false.
- **Fix:** Decided: the sketch is the behaviour. A `DelayFromMatchTimer` requires the match to last the delay. The table cell reads "matched: propagate. Not matched: fail", with a sentence on what that means; Breakdown 2.2b adds the test. This decision is reversed by DES-63: when the job fires on a gate that is not matched, nothing happens.

#### DES-48 — Rule C6 could be passed by giving the counter as the builder's `output`

- **Severity:** MINOR
- **Location:** Plan 2.2, 7.10 (rule C6); Breakdown 7.10
- **Found:** after the review, in an independent read of the corrected Plan 2.2.
- **Problem:** C6 was written, and implemented in Breakdown 7.10, as a check on a `GateSpec` with both `timer(...)` and `outputCounter(...)`. `LogicCircuit.Builder.output(SignalProcessor)` takes any processor, so a main root with a timer in a builder whose `output` is a `ConditionalSignalCounter` is the same pair of DES-16 and was accepted.
- **Evidence:** Plan 7.2, the `Builder.output` signature; no rule restricts its argument except C5.
- **Fix:** C6 names both ways of giving the main root an output counter. Breakdown 7.10 step 1 checks the second and has a test for it.

#### DES-49 — Smaller gaps in Plan 2.2 and its chunks

- **Severity:** MINOR
- **Location:** Plan 2.2, 7.10 (Acceptance); Breakdown 2.2b, 3.9
- **Found:** after the review, in an independent read of the corrected Plan 2.2.
- **Problem:**
  1. The paragraph on an event at exactly T was headed "The window excludes T" and then said the order is the engine's.
  2. Breakdown 2.2b's test of a restart while a match is held asserted that "no job from the abandoned run is scheduled". With a `DelayFromActivatedTimer` the new run schedules a job, so the Breakdown's meaning of "no job scheduled" could not be applied.
  3. Invariant 6 names two situations in which a match arrives with no job pending; only the first had a test.
  4. The timers take any `Timer`. A repeating one is rescheduled by the timer service after the action has cleared the handle, so its job could not be cancelled.
  5. The comment on `DelayFromActivatedTimer.matched` ("the job releases it") predated invariant 6; the File line of Plan 2.2 did not name `Sequence.java`; the Acceptance of Plan 7.10 listed accepted-form tests for C4 and S3 only, where Breakdown 7.10 has them for C5, C6 and S4 as well.
- **Evidence:** PR `DefaultTimerJobInstance.call` reschedules a trigger that has a next fire time; PR `PseudoClockScheduler.runCallBacksAndIncreaseTimer` fires every job due at or before the new clock value before it returns.
- **Fix:** 1: the paragraph is headed "An event at exactly T" and says what decides, for the pseudo clock and otherwise; the reference in Breakdown 2.2b follows. 2: the test states the expected jobs for each delay timer. 3: Breakdown 3.9 adds the test for a handler that keeps the sequence running after a `DELAY` failure. 4: Plan 2.2 states that the `Timer` is one-shot. 5: corrected in place. Also added to Plan 2.2, as an open possibility that is not built: a `TimeoutTimer` with an output counter meaning "N matches within T".

#### DES-50 — The redesigned delivery of Plan 6.1/6.13 kept a per-filter mark and a fixed walk order, which would have reintroduced BUG-10

- **Severity:** MAJOR
- **Location:** Plan 1.6, 4.3, 6.1, 6.13 Tier 1, 6.15, 6.21; Breakdown 0.2, 0.3, 1.6, 1.2, 6.1, 6.15, 6.21, 4.3
- **Found:** after the review, while confirming a suspected defect with a test.
- **Problem:** The corrected design of DES-12 kept the mark that decides whether an adapter receives an event on the filter: `DynamicFilter.deliveryEpoch`, incremented at the start of each filter's `assertObject`, and `seenEpoch` on the adapter compared with it. Plan 4.3 said of it: "The mark is per filter and per delivery, so it holds at any stack depth." Two things follow.
  1. An adapter registered on filter F1 while filter F0 is delivering an event is stamped with F1's epoch, which F1 then increments when it is visited. The stamp does not match and the adapter receives the event that registered it. That is BUG-10.
  2. Plan 6.13 Tier 1 visits the active filters of an object type in ascending bit position, which is filter order: the filter of step 0 is always visited before the filter of step 1. On the PR base the list is in the order the filters last became active, which puts the filter of the later step first in the common case and hides the defect unless a multi-input or beta-constrained step keeps the earlier filter linked. With the mask, two left tuples one step apart on single-filter steps of one type are enough. The redesign would have made the defect unconditional.

  The statement in Plan 6.13 Tier 1 that "a filter activated during the delivery is not in `active` ... and so does not see the event that activated it" is true and covers only a filter that was inactive. Plan 6.1's "no adapter receives one event twice" is true of an adapter and says nothing of a left tuple, which has a different adapter on each filter.

  Three smaller consequences of the same change: `ZeroAllocationTest` (Breakdown 0.2) called `AlphaAdapter.assertObject` with a null `PropagationContext`, which the fixed code reads; the benchmark sources call `DynamicFilter.assertObject` and `addSignalAdapter` with their old signatures and the benchmark's `SequencerMemory` stub lacks `getDeliveryEpoch()`; and the `break` of the PR's adapter loop relies on newly registered adapters being the tail of a linked list, which the swap-remove array of Plan 6.1 does not have.
- **Evidence:** BUG-10 and its tests for item 1. Item 2 by trace of the Plan 6.13 Tier 1 loop: `Long.numberOfTrailingZeros(active)` over positions "in filter order". A test of that case (two left tuples one step apart, single-filter steps, one event passing both filters) was run on the PR base before the fix and did not fail, and it asserted the reason: the list held filter 1 ahead of filter 0. Breakdown 1.6 adds the case as `bug10_fixedWalkOrderDoesNotDoubleAdvance`.
- **Fix:** Plan 1.6 owns the invariant "One event advances one left tuple by at most one step" and defines the mark as the propagation number of the event being delivered, held on the node memory for the duration of the delivery, read at registration and passed to each filter's delivery as an argument; no filter keeps an epoch. Plan 4.3, 6.1, 6.13 Tier 1, 6.15 and 6.21 are rewritten on it: 6.13 Tier 1 states that the fixed order is safe because of the mark and adds the test `bug10_fixedWalkOrderDoesNotDoubleAdvance` for the case the order creates; 6.1 uses the same number for registration and for "already delivered", and checks every adapter with no early exit; 6.15 passes the argument to `assertObjectBeta`; 6.21 passes it to `SignalAdapter.activate`. Plan 1.6 also states what is defined at the edges: one event may set several bits of one gate; a handle inserted again is a new delivery; nested delivery is not supported; every direct call supplies its own number. The four `bug10_*` tests are Verify lines of every chunk that changes delivery. Breakdown 0.2 passes a `PropagationContext` with an increasing number. The benchmark sources are to be updated for the changed signatures and the new interface method; Breakdown 0.3 checks that they compile.

#### DES-51 — Inconsistencies between the corrected sections

- **Severity:** MAJOR (item 1); MINOR (the rest)
- **Location:** Instructions G2, G5, P11; Plan 3.9, 7.6, 7.10; Breakdown 1.6, 2.1a, 3.9, 4.6e, 6.21, 7.6, 7.9, 7.10
- **Found:** after the review, in a read of the corrected documents as a whole.
- **Problem:** The corrections of DES-15 to DES-50 were each made within one topic. Read together, twelve places disagreed with each other or with text the corrections did not touch.
  1. G2 step 1 allowed no `new` in a method called from a hot method, and `SequenceMemory.record`, called from `SignalAdapter.receive`, grows the history array (Plan 3.7). Chunk 3.7a could not meet its own gate.
  2. Chunk 3.4 lists G5 and ports nothing, and the sentence that says where G5 step 1 does not apply named neither `CompositeController` nor the failure cause, nor the behaviours the Plan now defines beside a ported class.
  3. Chunk 4.6e uses `action(...)` in two of its tests and depended on 4.6b only.
  4. Chunk 6.21 adds a constructor argument to `SignalAdapter` and did not say what the benchmark sources give it; its search line was contradicted by a direct `addSignalAdapter` call in those sources.
  5. Two hand-wired test circuits of chunk 6.1 have no single main root, which rule C1 requires once chunk 7.9 moves them to the builders.
  6. Chunk 7.9 did not say that a migrated circuit step is given unbuilt; given built, every multi-step test repeats its indexes and rule S4 rejects it.
  7. The labelled `step` methods of 7.6 had no form for a `LogicCircuit.Builder`, the form 7.3 makes the common one.
  8. Instructions P11 allowed any number of modifiers; Plan 3.4 allows exactly one.
  9. `LogicGate.DELAY` (a job kind, 1) and `Sequence.DELAY` (a failure cause, 2) share a name, and the Breakdown wrote causes unqualified.
  10. The search of chunk 7.9 for the removed setters also finds `SequenceMemory.setOutput(Object)` and `ConditionalSignalCounter.setOutput`, which stay.
  11. Plan 3.9 counted three further tests where Breakdown 3.9 has four, and Plan 7.10 three accepted forms for the withdrawn C3 where Breakdown 7.10 has four.
  12. Chunk 1.6 listed three files that no step edits, and chunk 7.10 made a getter conditional that the code already has.
- **Evidence:** Each item by the two passages named. Item 4: the benchmark sources construct `SignalAdapter` in the `leafGates` and `BetaFilter` setups and call `filter.addSignalAdapter(adapter, -1L)` in the second. Item 12: PR `LogicGate.getSignalAdapterIndexes()`.
- **Fix:** 1: G2 step 1 names the one exception. 2: the G5 sentence is extended. 3: 4.6e depends on 4.6b and 4.6d, and the Parallelism Map is regenerated. 4: chunk 6.21 states the filter argument for each benchmark setup and scopes its search to the engine sources. 5 and 6: chunk 7.9 step 1 states how a step with no single main root migrates, and that circuit steps are given as builders. 7: `step(String label, LogicCircuit.Builder circuit)` is added to Plan 7.6 and chunk 7.6, and the sketch of Plan 7.6 passes builders. 8: P11 is reworded. 9: the Breakdown qualifies every cause, and Plan 3.9 states that the job kinds are unrelated to the causes. 10: the search line names what remains. 11: the Plan's counts follow the Breakdown. 12: corrected in place.

#### DES-52 — The path that gives a consequence an aggregate's result was described one edit short, and the result variable was not validated

- **Severity:** MAJOR
- **Location:** Plan 4.6 (the "`aggregate` result" bullet, the view items, the invariants); Breakdown 4.6e
- **Found:** after the review, in settling the items earlier checks could not verify.
- **Problem:** The result of `aggregate(result, onEnd, steps...)` is a variable bound to an output slot and to no pattern, and the rule's consequence reads it. Whether a variable with no pattern and no declaration reaches a consequence had not been traced. It does, by the path a step variable takes today, but three things were missing.
  1. The Plan said `LambdaConsequence` "reads a slot in two places". The supplier that reads the slot is constructed in a third, `initConsequence`, with the skip count and the slot and no `kind`; without a `kind` argument there the supplier cannot tell an output slot from a fact-handle slot.
  2. Nothing checked the variable. A global as `result` is not a fact variable, and the consequence is silently given the global. A result used by two aggregates, or one that is also a pattern's variable, silently takes the binding written last.
  3. Nothing said where the result may not be used. It has no `Declaration`, so a pattern constraint, an eval, a conditional named consequence or a dynamic salience or enabled attribute that names it dereferences null, when the KieBase is built or when the rule fires.
- **Evidence:** The canonical model makes no check of a consequence's variables at rule build. `KiePackagesBuilder.processConsequence` stores the null that `RuleContext.getDeclaration` returns for an unregistered fact variable and does not read it; `RuleTerminalNode.initDeclarations` stores `decls.get(name)` likewise, and step variables are already null there because `buildSequenceElement` adds no pattern to the rule. In `LambdaConsequence` a variable with a sequence entry never reads its declaration; the slot is read and cast to `FactHandle` in `declarationsToFacts` and in `SequencerFactSupplier.resolveAndStore`, and the supplier is constructed in `initConsequence` from `entry[SEQ_ENTRY_SKIP_IDX]` and `entry[SEQ_ENTRY_FILTER_IDX]`. A variable for which `isFact()` is false is resolved as a global.
- **Fix:** Plan 4.6 states the three places `LambdaConsequence` changes (`SEQ_ENTRY_KIND_IDX`, the `kind` argument of `SequencerFactSupplier`, the two reads) and gains the paragraph "The result variable of an aggregate": `aggregate` rejects a result that is not a fact variable, `SequenceScope.bindOutput` and `bindVariable` reject a second binding, and the result is readable by a consequence and by `SequenceContext.get` only. Invariant 12 is added. Breakdown 4.6e steps 2, 5 and 6 follow, with tests for the global, the duplicate bindings and each consequence path (a first-level `or`, `drools` plus the result, a named consequence).

#### DES-53 — What reads a view item's variables was not stated, and a sub-sequence of actions has none

- **Severity:** MINOR
- **Location:** Plan 4.6 (view items); Breakdown 4.6a, 4.6c, 4.6d, 4.6e
- **Found:** after the review, in settling the items earlier checks could not verify.
- **Problem:** `AggregateViewItem.getVariables()` returns `result` first, a variable that is not a pattern's, and `ActionViewItem.getFirstVariable()` returns null. Whether any consumer treats the first variable of a view item as a pattern variable, or dereferences it, had not been checked. None does. One case was missed: a `SubsequenceViewItem` whose steps are all actions has an empty array, and the default `getFirstVariable()` reads element 0, so `and(a, subsequence(action(f)))` would throw `ArrayIndexOutOfBoundsException` at the DSL call, before the validation that rejects it.
- **Evidence:** The default `ViewItem.getFirstVariable()` is `getVariables()[0]`. The constructors of `CombinedExprViewItem`, `ExistentialExprViewItem`, `TimedExprViewItem` and `AccumulateExprViewItem` store the first variable or compare it by identity; `CombinedExprViewItem.getVariables()` streams each expression's array, which fails on a null array. The calls that dereference a first variable are on a `PatternDefImpl` or `ExchangeDefImpl` after an `instanceof` test. `KiePackagesBuilder` calls `getVariables()` on constraints and on dynamic attribute suppliers, not on view items.
- **Fix:** Plan 4.6 gains "What reads a view item's variables" and states that `SubsequenceViewItem` overrides `getFirstVariable()` as `ActionViewItem` does, that `CountViewItem` and `AggregateViewItem` keep the default, and that `getVariables()` never returns null. Breakdown 4.6a step 1 adds the override; 4.6a, 4.6d and 4.6e add construction tests.

#### DES-54 — The DSL's callback types and the model equality of the new items were not decided

- **Severity:** MINOR
- **Location:** Plan 4.6; Breakdown 4.6a to 4.6e, 4.6.G
- **Found:** after the review, in settling the items earlier checks could not verify.
- **Problem:** The DSL's callbacks are `java.util.function` types. Elsewhere the canonical model uses its own functional interfaces, which are serializable and carry a fingerprint for model comparison, and its components implement `ModelComponent`. The Plan did not say whether the new view items and conditions must do the same, or what an incremental update does with a rule that holds a plain lambda. Nothing breaks, and the Plan now says why and what must not be done.
- **Evidence:** A lambda is fingerprinted only where it is passed to `LambdaPrinter.print` or wrapped in an `IntrospectableLambda`; `LambdaIntrospector` casts its argument to `Serializable`, so a `java.util.function` lambda passed there would throw `ClassCastException`. `SequenceConditionImpl`, `TimedConditionImpl`, `SequenceViewItem` and `TimedExprViewItem` implement neither `ModelComponent` nor `equals`. `ModelComponent.areEqualInModel` falls back to `equals`, so a rule with a sequence is always reported as changed and is removed and re-added. The executable-model code generator has no sequence handling, there is no DRL syntax, and `Sequence.writeExternal` throws. `Predicate1.test` and `Block1.execute` declare `throws Exception`, and the model has no `LongPredicate`.
- **Fix:** Plan 4.6 gains "Callback types and model equality" and invariant 11: the types stay `java.util.function`, are never passed to the lambda printer, and no sequence item implements `ModelComponent` or `equals`. Each of Breakdown 4.6a to 4.6e says so in its first step; 4.6b adds a test that two builds of one looping rule do not compare equal, and 4.6.G a search.

#### DES-55 — Session marshalling of sequence state was not mentioned

- **Severity:** MINOR
- **Location:** Plan 3.7, 4.6, new section 3.10; Breakdown 3.7a, 4.6b, 3.G, "Plan Sections With No Chunk of Their Own"
- **Found:** after the review, in settling the items earlier checks could not verify.
- **Problem:** `SequenceNodeMemory` is declared `Externalizable`, and the Plan adds per-tuple state that holds fact handles (the event history), arbitrary objects (the output slot) and a callback context. Neither document said what marshalling does with a session that contains a sequence node, so nothing told the implementer whether the new state has to be serializable.
- **Evidence:** `ProtobufOutputMarshaller.writeNodeMemories` has one case, `QueryElementNode`, and writes nothing for a `SequenceNode`; the `writeExternal` and `readExternal` of `SequenceNodeMemory` throw and are not called. `SequencerMemoryImpl` and `SequenceMemory` are not serializable. `writeTimers` looks up a writer by the class of the job context and calls it; the write context registers `BehaviorJobContext`, `ExpireJobContext` and `TimerNodeJobContext` only, so a session with a pending sequence deadline or gate timer fails with `NullPointerException`. No sequencing test marshals a session.
- **Fix:** Plan 3.10, "Session marshalling", states that marshalling is not supported for sequence state and is not added, that everything the Plan adds per left tuple is transient, that no new class is serializable and that no chunk touches `drools-serialization-protobuf`. Plan 3.7 and 4.6 point to it. Breakdown 3.7a and 4.6b say so in a step, 3.G has the search, and 3.10 is in the table of sections with no chunk. A `SequenceNode` case that fails with a clear error is left as separate work.

#### DES-56 — Three ports of the original's tests could not be made as written

- **Severity:** MAJOR
- **Location:** Plan, Test Strategy; Breakdown "How to Run a Chunk", 2.1b, 3.2, 3.3b, 3.6, 3.7b, 3.9
- **Found:** after the review, in settling the items earlier checks could not verify.
- **Problem:** The eight original test classes the Breakdown ports were read against the original engine and the Plan. All exist under the names used, none has a disabled test, and none asserts a behaviour the Plan now defines differently beyond the assertions the Breakdown already lists. The only commented-out assertions are in `testTimeoutWithCountFailure`. Three ports nevertheless fail as instructed, and several mechanical translations were left to the implementer.
  1. `PhreakSequencerSignalProcessorTimerTest` reads `PseudoClockScheduler.getQueue()` in thirteen live assertions. The method is in the original and not here, where the queue is a protected field.
  2. `PhreakSequencerSignalProcessorCounterTest`: chunk 2.1b maps `setInputSignalCounters` to `setInputCounters`, which the same chunk makes throw unless the array has one element per filter input; two tests pass one counter to a two-filter gate. The mapping of the constructor's arguments was not given either: the original's are (signal index, counter index, constraint), the new ones (counter index, matched bit, constraint), and a positional port gives a matched bit of 0 with every ported test still passing.
  3. `PhreakSequencerAggregatorTest`: the original builds every gate with gate 0, filter 0 and adapter 0. An adapter is created once per adapter index and stays bound to the filter it was created with, so with the three-filter layout of chunk 3.7b the parent's last step, reusing adapter 0, writes its event into slot 0. The chunk gave filters and no indexes.
  4. Not stated anywhere: the current-step helper before chunk 3.2; the event classes; `getEvents()`; unread locals and an uncalled helper; the `seq1` and `seq2` fields of the base test class; which two counter assertions change.
- **Evidence:** Line 91 of the original's `PseudoClockScheduler` (`getQueue()`), absent from the PR's class, whose `queue` is `protected` and whose `peek()` discards cancelled jobs. Lines 74 to 87, 163 to 176 and 202 to 210 of the original's `PhreakSequencerSignalProcessorTimerTest`. Plan 2.1, the constructor `ConditionalSignalCounter(int counterIndex, long matchedBit, LongPredicate constraint)`. `SequenceMemory.activateSignalAdapter`, which creates the adapter for an adapter index once, with the gate, bit and filter index of that call.
- **Fix:** The Plan's Test Strategy gains "Translations every port needs". The Breakdown gains "Porting conventions" under "How to Run a Chunk", with the scheduler translation line by line, and each porting chunk refers to it. Chunk 2.1b step 7 gives the constructor mapping, the `{counter, null}` arrays and the two changed assertions by line. Chunk 3.7b step 4 gives every gate, filter and adapter index, the events and the replaced assertions. Chunk 3.2 adds the two fields; chunk 3.6 names its two translated lines.

#### DES-57 — The hand-wired benchmarks had no way into a session, and nothing recorded their baseline

- **Severity:** MAJOR
- **Location:** Plan 0.1, 3.1; Breakdown 0.1, 2.1b, 3.1a, 3.2, 3.3b
- **Found:** after the review, in settling the items earlier checks could not verify.
- **Problem:** Chunk 3.1a gives the benchmark stub of `SequencerMemory` stack methods that do nothing. Whether any benchmark drives a sequence through the stub, so that `Sequence.complete` would take the wrong branch, had not been checked. No existing benchmark does, and the stubs are right. Three later benchmarks were the open case.
  1. `counterOverhead` (2.1b), `loopOverhead` (3.3b) and `subSequenceOverhead` (3.2) are "hand-wired", and nothing said how a hand-wired sequence gets into a session from the benchmark directory: the harness that does it for the tests is in the test sources. On the stub, `subSequenceOverhead` fails in `SequenceStep.activate`, because the stub's `getOrCreateSequenceMemory` returns null; with a memory, a child's completion would read depth 0 and notify the rule in place of advancing the parent.
  2. `counterOverhead` was to be compared with `signalThroughput`, which is built another way, so the delta would not be the counter's.
  3. Every phase gate compares "no benchmark in `baseline.txt`", and only chunks 0.1 and 5.5 write that file: the three benchmarks were never compared with anything.
- **Evidence:** The benchmark sources: every gate's output is `CountingSink`; no call of `Sequence.start`, `next`, `complete`, `abort` or `fail`, or of `Sequencer.start` or `stop`; `Support.memory` passes a null sequence; the stub returns null from `getOrCreateSequenceMemory`, `getSequenceMemory` and `getData`. Plan 3.1, `Sequence.complete` and Plan 3.2, `SequenceStep.activate` and `deactivate`. `run.sh` compiles every file of the source directory against the engine modules only, until chunk 0.1 adds the classpath of `drools-model-compiler`, which brings `drools-core` and `drools-kiesession`.
- **Fix:** Plan 0.1 states that a benchmark that runs a sequence runs in a real session, describes `SessionSupport`, and says where a benchmark added later records its first figures. Breakdown 0.1 adds `SessionSupport` to its files and steps. Chunks 2.1b, 3.3b and 3.2 build their benchmark with it, record figures in `baseline.txt` under a heading that names the chunk, and list that file; `counterOverhead` gets a variant with no counter. Chunk 3.1a step 6 and Plan 3.1 say why the stubs are correct.

#### DES-58 — Smaller gaps found with the callers of changed signatures and the lifecycle exits

- **Severity:** MINOR
- **Location:** Plan 3.1, 3.3; Breakdown 6.21, 7.2
- **Found:** after the review, in settling the items earlier checks could not verify.
- **Problem:** Every caller and implementer of each signature a chunk changes was listed, in the main and test sources of every module and in the benchmark sources, and compared with the chunk's file list. None is left out. Every exit of Plan 3.1 to 3.9 was checked against the premise of Plan 2.2 that a gate's deactivation cancels its job and is followed by a change of `stepEpoch`; it holds on each. Four gaps were found on the way.
  1. Chunk 6.21 removes a constructor argument of `SequenceMemory`; its benchmark step named the other changed constructors and not this call in `Support.memory`.
  2. `KiePackagesBuilder` constructs a `LogicCircuit` in two places. Chunk 7.2 replaces them by implication, its search did not look for them, and chunk 7.9 makes the constructor private without listing that file.
  3. `DefaultController.restart` on a memory already at `steps.length` skips the deactivation and starts the sequence; for a child that is no longer on the stack this would corrupt the stack. Nothing in the engine does it, and the Plan did not say that a direct caller must not.
  4. Removing a rule from a live KieBase does not go through `Sequencer.stop`. It is the PR's behaviour and outside the Plan, which did not say so.
- **Evidence:** 1: `Support.memory`, `new SequenceMemory(...)` with two adapter arrays. 2: the two `Step.of(new LogicCircuit(...))` calls of `buildSequenceElement`. 3: Plan 3.3, the sketch of `restart`; Plan 3.9, the first line of `fail`. 4: the code that removes a rule's nodes has no case for a `SequenceNode`; this was established by search and was not traced further.
- **Fix:** 1: chunk 6.21 step 6 names the call. 2: the search of chunk 7.2 includes `new LogicCircuit(`. 3: Plan 3.3 states that `restart` on a finished memory is not supported and that a caller outside the event path checks the step first. 4: Plan 3.1 states that rule removal from a live KieBase is out of scope. One further question from the same check, what a parent gate's reset of a timed input gate means for that gate's pending job, is open and is not applied here. It is settled by DES-63.

#### DES-59 — A veto reset everything an attempt owns except `onStart`, and "activation" named two different things

- **Severity:** MODERATE
- **Location:** Plan 3.1, 3.3, 3.4, 3.5, 3.7, 4.1; Breakdown 3.3a, 3.3b, 3.5, 3.2, 3.7a, 4.1
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** Under DES-30 a veto restart sets the count to 0, clears the data, the history and the sequence's output slot, and arms a new deadline: every piece of state returns to what it was when the sequence was activated. `onStart` was the one thing not repeated. `onStart` is where a sequence sets up what its passes need, so a sequence whose `onStart` puts a new list in the output slot and whose `onEnd` adds to it had a null output after a veto and nothing to create the list again; the next `onEnd` failed. Nothing told a callback that the passes whose `onEnd` it had already run were discarded. The text also contradicted itself: Plan 3.3 said a veto "discards the whole activation" and, in the same paragraph, that "the activation is the same one"; Plan 3.5 said the restart "begins the same activation again".
- **Evidence:** Traced on the Plan's sketches of `Sequence.start` and `DefaultController.restart`. The alternatives were traced as well. "Retry the current pass only" makes a loop differ from the same steps written out, where a veto returns to step 0, and leaves "discard every pass" impossible to write, while under the rule kept here a pass-scoped veto is still written with a sub-sequence. Keeping the count and the output while re-arming the deadline lets a loop of three passes under a deadline take nearly two deadlines. The original has no veto, and its `onStart` ran in `Sequence.start` only.
- **Fix:** The decision of DES-30 stands and is stated in three defined terms (Plan 3.3, "Activation, attempt, pass"): an activation is the time on the stack, an attempt runs from a start or a veto restart to the next, and a pass is one run through the steps. A veto discards the attempt. `onStart` runs once per attempt: `DefaultController.restart` calls it after the output slot is cleared and before the first step is activated (Plan 3.3 sketch, 3.5). Plan 3.3 corrects the `onStart` row of the `getCount()` table to 0 and records that resetting the count at activation is a deviation from the original; 3.4, 3.7 and 4.1 use the terms; 3.7 states that state an `onEnd` keeps outside the output slot is not rolled back and is reset in `onStart`. Breakdown 3.5 adds the line and changes its test from "a veto restart calls neither" to "calls `onStart` once more and not `onEnd`"; 3.7a orders its output line before it and adds a test of an `onStart` that creates the result; 3.2 and 4.1 assert the call counts.

#### DES-60 — What `SequenceContext.get` returns, and what it cannot read, were stated loosely

- **Severity:** MINOR
- **Location:** Plan 4.6 (`SequenceContext`, invariant 10); Breakdown 4.6b
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** The method's shape holds: one keyed lookup, no allocation, one context per left tuple and sequence, and a `SequenceNode` is shared only by `Sequence` identity, so no other rule or left tuple is exposed. Four statements about it did not. "Null when not matched in the current pass" is exact only for the callback's own sequence, and a slot is written before any counter or gate sees the event, so it can be non-null for an input that has not matched its gate. Which event is returned when a pattern matched several times was not said. Invariant 10, "what the rule's consequence would be given", is false for a variable bound outside the `sequence(...)`: the consequence reads it and `get` throws. And a wrong variable cannot be rejected when the rule is built, because a callback's body is opaque; the Plan did not say when it fails.
- **Evidence:** PR `SignalAdapter.receive` (the slot is written first); PR `KiePackagesBuilder.java:601-622` (an absence pattern is given a filter and no variable binding); PR `LambdaConsequence.java:122-152` (the consequence reads variables of the tuple and of every sequence of the rule). The original's callbacks read the count and the event stream by position and had no lookup by variable.
- **Fix:** Plan 4.6 states the value as the most recent event that passed the pattern's filter since its sequence last cleared its slots, whether or not its gate or counter has matched; what is read across nesting levels; that a variable bound outside this `sequence(...)` or by an `absent` pattern is not readable in this version and that callers must not rely on the exception; and that a wrong variable fails at the first event that runs the callback. Invariant 10 is restricted to variables in `bindings`. Reading a variable bound outside the sequence through the left tuple is recorded as an open possibility, not built. Breakdown 4.6b puts the wording in the Javadoc and adds tests of the most recent event, of the three unreadable kinds of variable, and of where the exception surfaces.

#### DES-61 — With a counted veto input, the events the guard lets through entered an aggregate's history

- **Severity:** MODERATE
- **Location:** Plan 3.7 (invariant 2), 4.6 ("`absent(count(c, pattern))` is supported"), 6.11; Breakdown 3.7a, 4.6c, 4.6e
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** Invariant 2 of Plan 3.7 listed the inputs of veto trees among the recorded events (DES-26). That was unobservable while every event on a veto input restarted the sequence and emptied the history. DES-42 then allowed a counter on a veto input: under `absent(count(atLeast(3), x))` the first two `x` events restart nothing, stay in the history, and reach the aggregate's `onEnd` as events of the pass. The meaning of the constraint in that position was also stated for `atLeast` only.
- **Evidence:** Traced on the sketches of Plan 2.1 and 3.7: `receive` records before the counter runs. For the constraint: the veto gate has one input and propagates the moment its counter matches, and `resetPrior` then zeroes the counter, so the count never passes the first value for which the constraint is true. `exactly(n)` and `atLeast(n)` are therefore the same there, a constraint true at 1 is a plain `absent`, and the counter can never fail the sequence in this position.
- **Fix:** Veto inputs are never recorded. An adapter whose output is in a veto tree gets `records = false` when it is created, from `SignalProcessor.isVetoInput()` (false by default, a field on `LogicGate` assigned by `LogicCircuit`'s constructor, forwarded by an input counter); `receive()` is unchanged and nothing is added to the event path (Plan 3.7, "Inputs of a veto tree are not recorded", invariant 2; Plan 6.11). A gate that feeds both a veto tree and the main tree records. Plan 4.6 states what each constraint means inside `absent` and when the count restarts. Breakdown 3.7a adds the method, the flag and two tests; 4.6c tests `exactly(n)`, a constraint true at 1, and that no case fails the sequence; 4.6e tests the history of an aggregate with a counted guard.

#### DES-62 — The reason for rejecting `count` over a revertible composite was wrong, and an output counter on a revertable child gate loses the reversion

- **Severity:** MODERATE
- **Location:** Plan 4.6 ("`count` over a revertible composite is rejected", the engine-API-only list), 4.7, 7.10; Breakdown 4.6c, 7.10, 7.9
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** DES-39 rejected the form because such a gate "propagates once per activation" and the counted step "never completes". Neither holds in general. A revertable gate propagates again each time it stops being true and becomes true again, with the bits of its other inputs kept, so `count(exactly(2), and(noneOrAll(a, b), c))` completes on `c, a, b`, with one `c`; `noneOrAll(a, b)` counts 1 at activation and 2 when both have arrived; and `oneOf(noneOrAll(a, b), c)` reaches 2 without a restart, because a child's reversion arrives through `clearInputBit`, which does not take the veto path. Only a composite whose one revertable part is a `oneOf` over patterns stops at 1. The rejection is still right, for a different reason: on a revertable gate a count is a count of transitions, not of occurrences. The statement that the engine needs no rule was also wrong. An output counter stands between a gate and its parent and does not pass a reversion on (Plan 4.7), so a revertable child gate whose counter has set the parent's bit can revert and leave the bit set: an XNOR gate with an `atLeast(1)` output counter under an AND gate lets the AND gate complete while the XNOR gate is in its partial state.
- **Evidence:** PR `LogicGate.java:117-137` (`consume`: a match propagates only when the flag is clear; the reversion branch), 141-157 (`clearInputBit`: no `reversionOutput`), 164-172 (`resetPrior`: no reset when `statusCanRevert`); Plan 4.7 ("`ConditionalSignalCounter` does not override it"). Each case was traced event by event on that code and the counter sketch of Plan 2.1. The original had no reversion.
- **Fix:** Plan 4.6 replaces the rationale with the four traced cases and changes the message of the check to "on such a gate a count is not a count of occurrences". New rule C7 in Plan 7.10: an output counter on a revertable gate is allowed only on the root of a tree, where the counter's output ends the step or restarts the sequence and there is no parent bit to clear; Plan 4.7 states why forwarding the call from the counter would not repair the child case. The engine-API-only entry of Plan 4.6 is qualified. Breakdown 7.10 implements C7 with a rejected and an accepted circuit, the accepted one also run; 4.6c asserts the new message. No existing chunk test puts an output counter on a revertable child gate; chunk 7.9 says to stop if its migration finds one.

#### DES-63 — A `DelayFromMatchTimer` failed the sequence for a match that no longer existed, and the reset of a timed gate by its parent was undecided

- **Severity:** MODERATE
- **Location:** Plan 2.2 (semantics table, timer action, invariants 4 and 8, tests), 3.9; Breakdown 2.2a, 2.2b, 3.9; Instructions G5
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** DES-47 decided that a `DelayFromMatchTimer` job that fires on an unmatched gate fails the sequence. Traced, the rule depends on timing that the rule author does not control: a gate that matches, reverts and matches again survives when the second match comes inside the first delay, because `schedule` replaces the job, and the same three events fail the sequence when the second match comes after it. The failure also arrives one delay after a match that has gone. It contradicted the sentence beside it, "a gate that never matches schedules nothing and has no deadline", since a reverted gate is not matched and had one; and it differed from the decision for a `TimeoutTimer`, where a reverted gate waits (DES-46). "The match must hold for T, or fail" is already written as a following NOR step with a `DelayFromActivatedTimer`; releasing a match once it has been stable for T could not be written at all. Separately, a parent gate that propagates without a timed input gate resets that input through `resetPrior` and does not cancel its job, and what the job then does was left open (DES-58).
- **Evidence:** Traced on the `execute` and `onMatched` sketches of Plan 2.2. In the original the `DELAY` job kind was used by `DelayFromMatchTimer` only; its unmatched branch called `Sequencer.fail`, whose body is empty, and no gate could revert; `testDelayFromMatch` has no unmatched case. The original therefore decides nothing here.
- **Fix:** When the job of a `DelayFromMatchTimer` fires on a gate that is not matched, nothing happens: the step waits, and a later match starts a new delay. A third job kind, `LogicGate.DELAY_FROM_MATCH`, carries the rule; `DELAY`, the delay from activation, keeps "otherwise fail", and cause `DELAY` arises only from a `DelayFromActivatedTimer` (Plan 2.2 table, sketch and invariant 8; Plan 3.9). The parent-reset case is settled by one rule: a held match is discarded by the reset, the job stays scheduled, and when it fires the action applies the rule of its kind to the gate as it then is (Plan 2.2, "A timed gate reset by its parent", invariant 4); nothing is added to `resetPrior`. Breakdown 2.2a declares the third kind; 2.2b branches on it, replaces the test "must last the delay" with one that nothing fails and a later match is released, and adds one reset test per kind; 3.9 adds a test that no handler is called. Instructions G5 is reworded.

#### DES-64 — The failure cause was an `int`, the handler was not told what failed, and a child's handler could not reach its parent

- **Severity:** MODERATE
- **Location:** Plan 2.1, 2.2, 3.1, 3.8, 3.9, 4.2, 4.6; Breakdown 2.1a, 2.2b, 3.1a, 3.1b, 3.8, 3.2, 3.9; Instructions G5
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** DES-31 gave the handler the cause as an `int` constant on `Sequence`. Three things were missing or weak. The constants shared a subsystem with the job kinds of Plan 2.2, giving two `DELAY` values that differ, which the Plan needed a paragraph to keep apart; and a `public static final int` is copied into every handler compiled against it, so the values could never be renumbered. The handler was not told which object failed: with a `TimeoutTimer` allowed on any gate (DES-46) a step can hold several timed gates and several counters, and a counter's state cannot be read back from the memory, where a clear matched bit means both "not yet matched" and "stopped matching". And Plan 3.9 told a child's handler to call `parentMemory.getSequence().fail(...)` while no API yields the parent's memory: the stack interface had no such accessor, `getSequenceMemory(Sequence)` needs the parent `Sequence`, and `Step.getParentSequence()` is not restored.
- **Evidence:** Plan 3.1 (the stack interface), 3.8 and 3.9 as written. The failure path is cold, so neither an enum nor a further argument costs anything there. Adding a parameter to `StepFailureHandler.onFail` after handlers exist would break each of them.
- **Fix:** `enum FailureCause { DEADLINE, STEP_TIMEOUT, DELAY, COUNTER }` nested in `Sequence`, asked for by Plan 2.1 under Instructions G6 step 4. `Sequence.fail(SequenceMemory m, FailureCause cause, SignalProcessor source, ValueResolver vr)`, `StepFailureHandler.onFail(Step step, FailureCause cause, SignalProcessor source, SequenceMemory memory, ValueResolver vr)` and the matching `Step.onFail`; the source is the `LogicGate` for `STEP_TIMEOUT` and `DELAY`, the `ConditionalSignalCounter` for `COUNTER`, and null for `DEADLINE`. `SequencerMemory.getParentSequence(SequenceMemory child)` returns the entry below the child on the stack, null for the root. Plan 3.9 states the rule for a failure handed to the parent: it carries the child's source, and `DEADLINE` with a null source is the receiving sequence's own deadline. Breakdown 2.1a introduces the enum and the `source` argument; 3.1a introduces `getParentSequence`, with its stub in the benchmark's `StubSequencerMemory`; 2.2b, 3.1b, 3.8, 3.2 and 3.9 use the new signatures, and 3.9 adds tests of the source and of a failure handed to the parent.

#### DES-65 — A `TimeoutTimer` on a gate that matches at activation can never fire

- **Severity:** MINOR
- **Location:** Plan 2.2 ("A `TimeoutTimer` may be on any gate"), 7.10; Breakdown 2.2a, 7.10, 7.9
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** The withdrawal of rule C3 (DES-46) was traced again for a non-revertable child gate, a revertable child gate and a veto-tree gate, through a match before T, no match by T, a job fired and queued before the match, a match followed by a reversion with and without a second match, a restart and a loop pass. It holds, and so does "not re-armed on reversion": the requirement "matched within T of its activation" was met, a re-arm for the remainder is undefined once T has passed, and a re-arm for a full T is a different meaning. Two things were not said. On a veto root the timer is observably the same as on the main root. And a `TimeoutTimer` on a gate that matches at activation has its job scheduled and cancelled inside one `activate` call, so the timeout says nothing and nothing reports it.
- **Evidence:** Plan 2.2, "Activation order" and the `onMatched` sketch: `activated` schedules, the gate function is then evaluated, and `matched` cancels. In the original the one test of the timer puts it on a single root AND gate.
- **Fix:** Plan 2.2 adds both statements. New rule C8 in Plan 7.10: a gate with a `TimeoutTimer` does not match at activation. Breakdown 7.10 implements it with rejected and accepted circuits. The activation-order test of Breakdown 2.2a, which used a `TimeoutTimer` on such a gate, uses a test-local recording timer, so that chunk 7.9 can migrate it to the builders; 2.2a also runs its veto-gate cases with the timer on the main root. DES-71 withdraws rule C8: the case is defined engine behaviour, and the defect that C8 was meant to catch is in the DSL.

#### DES-66 — The DSL showed a rule author the engine's count, so `getCount() < n` made *n* + 1 passes

- **Severity:** MODERATE
- **Location:** Plan 3.3, 4.6 (`SequenceContext`, invariant 13); Breakdown 3.3b, 4.6b, 4.6d, 4.6e; Instructions G5
- **Found:** after the review, in a check of the decisions made during it from first principles.
- **Problem:** DES-29 kept the original's order, test and then increment, and exposed the same value in the DSL without adapting the predicate. For the engine that is right: it is the original's field, and the ported tests assert it. In the DSL, which is new and hard to change later, `.loop(c -> c.getCount() < 3)` reads as three passes and makes four, and the Plan had to tell its reader to write `n - 1`. The name also sat beside `count(constraint, step)`, which counts something else.
- **Evidence:** orig `LoopController.end`: read the count, test the predicate, set the count plus one. orig `PhreakSequencerSequenceLoopTest`, `PhreakSequencerSubsequenceLoopTest` and `PhreakSequencerAggregatorTest` all use `m.getCount() < 2` for three passes; the first asserts counts of 0, 0, 1, 1, 2, 2, 3 and 3 after the end, the second 1, 2, 3 for its first child. The original never reset the count.
- **Fix:** `SequenceContext` has `int getPass()` in place of `getCount()`: the 1-based number of the current pass, `memory.getCount() + 1`, the same value in an action, in `onEnd` and in the loop predicate of that pass, and 1 in a sequence that does not loop. `.loop(c -> c.getPass() < n)` makes *n* passes (Plan 4.6, "`getPass()`, not the engine's count", invariant 13). The engine, `SequenceMemory.getCount()` and the ported tests are unchanged, and the Plan 7.3 example, which is on the engine's builder, keeps `getCount() < 2`. Plan 3.3 records that resetting the count at activation is a deviation from the original. A declarative `times(n)` is recorded as an open possibility, not built. Breakdown 4.6b, 4.6d and 4.6e use `getPass()` in every DSL predicate and assert its value at each point.

#### DES-67 — The delivery design assumed one delivery at a time on a node

- **Severity:** MAJOR
- **Location:** Plan 0.3, 1.2, 1.6, 4.3, 5.1, 6.1, 6.3, 6.11, 6.13 Tier 1, 6.15, 6.21, 7.11; Breakdown 0.3, 0.1, 1.6, 1.2, 6.1, 6.21, 6.15; Instructions G2, G3
- **Found:** after the review, while settling open checks by test.
- **Problem:** The design of DES-50 took the propagation number of the event being delivered as the mark, held it in one field of the node memory that was cleared when the delivery ended, and compared an adapter's stamp with it for equality. A delivery can begin inside another delivery to the same node (BUG-11), and the design had no answer for it in any section:
  1. Plan 1.6 defined the mark so that it could neither survive an inner delivery nor order two events.
  2. Plan 6.1 removed an adapter by moving the last adapter into its slot, during a walk as at any other time, and relied on a per-adapter `seenEpoch` to avoid a second visit. An inner walk of the same filter moves adapters under the outer walk and overwrites `seenEpoch`, so the outer walk could miss an adapter or deliver to one twice (the fault of BUG-12 in another form).
  3. Plan 6.13 Tier 1 did not say what the outer mask walk does when an inner delivery changes the live mask, and kept nothing of the depth count because it had no deferred removal; that part holds, and was not stated.
  4. Plan 6.21 set the active bit from `size`, which with slots freed during a walk no longer says whether a filter has an adapter.
  5. The walk of the first form of the third fix commit recorded its visits in one field per adapter, which an inner delivery overwrites (BUG-12).
- **Evidence:** BUG-11 and its six tests for item 1; BUG-12 and its test for item 5; items 2 to 4 by trace of the Plan's sketches with one delivery inside another through the same filter.
- **Fix:** Plan 1.6 is rewritten on the committed code: the node's count, the registration stamp, "an event reaches only adapters whose stamp is below the count at which its delivery began", the propagation number only for the second object type of one insert, the depth count per alpha adapter, and one rule for what a walk follows: nothing is unlinked while a delivery to that alpha adapter is in progress. The rule held for the filter list; the commit applies it to each filter's adapters as well (an adapter that leaves is retired and stays linked; the fix for BUG-12), so a walk visits every linked adapter once, tests its stamp and records nothing. The redesign sections each state how they keep the rule:
  - *6.1, dense array.* While a delivery to the filter's alpha adapter is in progress no adapter changes position: a removal frees its slot (the slot is set to null) and an addition is appended beyond the `end` each walk read when it began. Each walk checks the stamp of every adapter in `0..end-1` and passes over null slots; there is no early exit, no store per adapter, and nothing per walk. The filter reads the node memory's depth count and has none of its own; `endDelivery` has the freed slots closed (`sweepRetired()`) when the count returns to zero. Outside such a delivery a removal is the swap-remove. `registered` counts the adapters and gives `isEmpty()`.
  - *6.13 Tier 1, mask walk.* The set of filters a walk has still to visit is a local, intersected with the live mask after each filter; the live mask is changed only by registration and removal. An inner delivery therefore changes what the outer walk will visit only by emptying a filter (dropped at the next intersection) or by activating one (not in the local set; its adapters are stamped above the outer mark in any case). A filter is not unlinked, so `removeActiveFilter` clears its bit at once; `delivering[]`, `pendingRemoval[]` and the `adapterIdx` arguments stay, for the adapters, and `endDelivery` sweeps the filters of the alpha adapter. The count, epoch, mark and last pair stay.
  - *6.15* moves the second walk as it is; *6.21* takes a new stamp at each `activate` and sets the active bit from `registered`; the tables of 6.3 and 6.11, the diagram of 5.1 and the field list of 7.11 name the fields as they are.

  The four `bug10_*` tests, the six `bug11_*` tests and the two `bug12_*` tests are Verify lines of every chunk that touches delivery (Breakdown 1.6, 1.2, 6.1, 6.21, 6.15), with the new tests `bug11_nestedDeliveryChangesTheActiveFiltersUnderTheOuterWalk` (1.6), `bug11_slotFreedDuringADeliveryIsClosedWhenTheDeliveryEnds`, `bug11_slotsFreedByANestedDeliveryStayFreedUntilTheOuterDeliveryEnds` and `bug11_adapterRemovedOutsideADeliveryLeavesNoFreedSlot` (6.1), `bug11_filterEmptiedDuringADeliveryIsInactiveBeforeItsSlotsAreClosed` (6.21) and a nested case in the tests of 6.15. Instructions G2 and G3 are reconciled with the calls and the stores on the delivery path.

#### DES-68 — Lifecycle code continued after a call to caller code that could have stopped the sequence

- **Severity:** MODERATE
- **Location:** Plan 3.1, 3.3, 3.5, 3.6, 3.9; Breakdown 3.3a, 3.3b, 3.5, 3.4, 3.2, 3.6
- **Found:** after the review, while settling open checks by test.
- **Problem:** `Sequence.start` called `onStart` and then started the controller; `DefaultController.next` called `onEnd` and then `end`; `restart` called `onStart` and then `start`; `LoopController.end` tested its predicate and then incremented the count and started a pass or completed; `ActionStep.activate` ran its action and then called `next`. Each of these calls runs caller code, and in a session that is not thread-safe caller code that advances the pseudo clock runs a timeout action before it returns. A deadline that is armed at that moment fails the sequence: the stack is cleared and every memory is at `steps.length`. The engine code then went on with the stopped memory: it activated a step, armed a deadline or called `match` on a sequence that had failed. An event inserted from the same code is delivered at once as well, but cannot reach the calling sequence at these call sites, which have no adapter registered at that moment.
- **Evidence:** The delivery of a timer action inside `advanceTime` and of an insert inside the insert is pinned by `defined_eventInsertedDuringADeliveryIsDeliveredBeforeTheInsertReturns` and `bug11_adapterRemovedByATimeoutInsideADeliveryDoesNotReceiveTheEvent`. The continuation is by trace of the Plan's sketches; none of the five call sites exists on the PR.
- **Fix:** One rule in Plan 3.1: around each call to caller code the engine reads the memory's `stepEpoch` and `runEpoch` before the call and returns when either has changed after it. The sketches of 3.1, 3.3 and 3.6 carry the check. A failure handler needs none, because it is the last thing `Sequence.fail` does (Plan 3.9). One test per call site, written by the chunk that first has a deadline armed there: `onEnd` and `onStart` in a veto restart (3.5), the action (3.6), the loop predicate (3.4), `onStart` in `Sequence.start` (3.2); a second test for `onEnd` and the action inserts an event for another left tuple.

#### DES-69 — Eight behaviours of the engine were assumed and not stated

- **Severity:** MODERATE
- **Location:** Plan 1.6 ("Defined behaviour"), 2.2, 3.1, 3.10, 7.11, Test Strategy; Breakdown "Commands", 0.3
- **Found:** after the review, while settling open checks by test.
- **Problem:** Earlier checks had left eight items open, and the Plan's sections were written as if each had the convenient answer: whether an event inserted during a delivery is delivered inside it; whether one event may satisfy two inputs of one step; what an update or a second insert of an event does; whether every delivery has a propagation context and whether adding a rule replays events; which threads may touch a node's memory; how a timer action and an insert are ordered; what completion runs inside; and what a marshalled session keeps.
- **Evidence:** Twelve `defined_*` tests in `SequencingReviewReproducerTest`, added by the third fix commit and passing on it, and code reading for the parts a test cannot show (`KnowledgeBaseImpl.checkParallelEvaluation`, `CompositeDefaultAgenda.addPropagation`, `ConcurrentExecutionStateMachine.toExecuteTask`, `ProtobufOutputMarshaller.writeNodeMemories`).
- **Fix:** Each is written into the Plan as defined behaviour, with the test that pins it:
  - *Plan 1.6:* one event satisfies every input of a step that accepts it, as in the original (`defined_oneEventSatisfiesTwoInputsOfOneStep`, `defined_oneEventOfASubtypeSatisfiesSupertypeAndSubtypeInputsOfOneStep`); an update is not a delivery and a handle inserted again is a new one (`defined_updateOfAnEventDoesNotDeliverItAgain`, `defined_updateOfADisconnectedEventDeliversItAgain`); with KieBase mutability disabled, an event held only by sequence nodes is disconnected as soon as it has been delivered, and the sequence memory still holds its handle; an insert during a delivery is delivered before it returns in a session that is not thread-safe and is queued behind the delivery in a thread-safe one (`defined_eventInsertedDuringADeliveryIsDeliveredBeforeTheInsertReturns`, `defined_eventOfAnotherObjectTypeInsertedDuringADeliveryIsDeliveredBeforeTheInsertReturns`, `defined_threadSafeSession_eventInsertedDuringADeliveryIsQueuedBehindIt`); every delivery has a propagation context and events are not replayed to a rule added later.
  - *Plan 2.2:* a timer action and an insert are ordered by execution; in a thread-safe session an event inserted before the deadline and not yet flushed loses to the timeout (`defined_threadSafeSession_timeoutBeforeTheFlushFailsASequenceWhoseEventIsQueued`, `defined_threadSafeSession_timeoutQueuedDuringADeliveryIsStaleOnceTheGateHasMatched`).
  - *Plan 3.1:* completion evaluates the path at once, and a sequence complete at activation matches once per tuple (`defined_sequenceCompleteAtActivationMatchesOncePerTuple`).
  - *Plan 3.10:* a marshalled session loses sequence progress, and marshalling fails while a sequence timeout is scheduled (`defined_marshalledSessionLosesSequenceProgress`, `defined_marshallingFailsWhileASequenceTimeoutIsScheduled`).
  - *Plan 7.11:* the threading rule as it holds today, the one overlap in a thread-safe session, and that `ParallelExecutionOption.FULLY_PARALLEL` is not rejected. Rejecting it is recorded as an open decision and is not work of any chunk.

#### DES-70 — Contradictions left by three sets of edits made one topic at a time

- **Severity:** MODERATE
- **Location:** Plan 0.3, 1.6, 3.6, 4.6, 5.1, 6.1, 7.10, Test Strategy; Breakdown 0.3, 2.1b, 4.6c, 6.1, 6.21, 7.2, 7.10; Comparison 2.4 and 3.7; Findings summary
- **Found:** after the review, in a second read of the corrected documents as a whole.
- **Problem:** The failure-handling decisions, the open checks and the event-delivery rewrite each landed within their own topic. Read together they disagreed in ten places:
  1. The third fix commit holds two `bug12_*` tests. The Plan described one, and named one in the acceptance lines of 6.13 Tier 1 and 6.1 and in the Test Strategy; the Breakdown called "the delivery tests" eleven (they are twelve: four, six and two); the Comparison counted eight regression tests as seven; the findings summary gave the suite as 298 tests (219 and 79), where it is 299 (219 and 80).
  2. `withinStepMatchesImmediatelyOnActivation` builds `within(5 s, noneOrAll(a, b))`, a `TimeoutTimer` on an XNOR gate, and expects the sequence to fire. Rule C8 rejects that circuit. The DSL has no check of its own for the form (`hasPositiveTrigger` and `validateActivationMatching` see only the `within` wrapper), so the rejection comes from the circuit builder, yet Breakdown 7.10 said every `PatternDSLSequence*Test` passes unchanged and no chunk said what the DSL does with the form.
  3. Breakdown 7.2 said "rules C1 to C8" are added by 7.10, which includes the withdrawn C3 and the constructor-checked C2. 7.10 had no rejecting test for C2 and none for a spec that is the root of two trees, which C1 names.
  4. Breakdown 2.1b and the chunks after it use "no adapter registered", which Notation defines through `getActiveFilterMask()` of chunk 1.6, and none of them depended on 1.6.
  5. Chunk 6.1 deleted "the retired flag" of the third fix commit, which names a field of `DynamicFilter` (the head of the chain) and not the four members the chain keeps on `SignalAdapter` (`retired`, `nextRetired`, `isRetired`, `retire`, `clearRetired`); the array design has no use for any of them.
  6. Chunk 6.21 removed `removeActiveFilter` from `SequencerMemory` and did not say that `Support.StubSequencerMemory` loses its copy.
  7. The allocation tree of Plan 5.1 wrote `beginDelivery(epoch)`; the method takes the alpha adapter's index first.
  8. Plan 3.6 said an action step "fires once per activation"; it runs each time its step is activated, which in a loop is once per pass.
  9. Comparison 2.4 listed `registrationEpoch` as the adapter's field without saying that the third fix commit replaced it with a stamp.
  10. Plan 7.10 did not say that the one DSL form C8 rejects exists, so a reader of 4.6 could not find where a timeout on a gate that matches at activation is refused.
- **Evidence:** The documents read against the committed code of the third fix commit (`DynamicFilter`, `SignalAdapter`, `SequenceNodeMemory`, the second `bug12_*` test, `ViewPatternBuilder`, `KiePackagesBuilder`, `PatternDSLSequenceWithinTest`) and against each other, by searching for every retired term and listing every declaration and call of each changed signature.
- **Fix:** Each is corrected where it stands. (1) The second `bug12_*` test is described in Plan 1.6 and named wherever the first was; the counts are twelve delivery tests, eight regression tests and 299 tests run. (2) Decided: the circuit builder's C8 is the defined result for `within(d, noneOrAll(a, b))`, `within(d, or(noneOrAll(a, b), c))` and `within(d, oneOf(noneOrAll(a, b), c))`, with the message prefix `LogicCircuit: gate[`; `within(d, and(a, noneOrAll(b, c)))` and `within(d, oneOf(a, b))` are accepted. Plan 4.6 states it, Breakdown 7.10 adds a step that renames and rewrites the existing test to expect the rejection (and lists `PatternDSLSequenceWithinTest` in its Files), and 4.6c tests the other forms in the same class. (3) 7.2 names rules C1, C4 to C8 and says where C2 and C3 stand; 7.10 gets a C2 line and the two-trees case, and the Plan's acceptance sentence says where C2 is tested. (4) 2.1b depends on 1.6. (5) 6.1 and Plan 6.1 list the retired chain's members. (6) 6.21 removes the stub's method. (7) to (9) are wording. The Parallelism Map is regenerated.

#### DES-71 — Rule C8 closed a defined engine behaviour; the defect is `within` over a guard in the DSL

- **Severity:** MODERATE
- **Location:** Plan 2.2 ("A `TimeoutTimer` may be on any gate"), 4.6, 7.10 (rule C8), Test Strategy; Breakdown 2.2a, 4.6c, 7.2, 7.9, 7.10
- **Found:** after the review, in a check of rule C8 against the code and the existing test.
- **Problem:** Rule C8 (DES-65) rejected a gate with a `TimeoutTimer` that matches at activation, on the ground that the timeout could never fire. Three facts show that the rule was in the wrong layer.
  1. In the engine a gate with a `TimeoutTimer` that is already true when its step activates advances the step at once and its job never fires (`LogicGate.activate`; Plan 2.2, "Activation order"). That is defined behaviour and agrees with the meaning of the timer: the gate matches within T of its activation. The circuit builder has no reason to reject it.
  2. In the DSL a bare `noneOrAll(a, b)` step is a guard: `ViewPatternBuilder.rewriteRevertingGateSteps` folds it into the next positive step as `and(noneOrAll(a, b), next)`. `hasPositiveTrigger` does not look inside a `TimedExprViewItem` and returns true for it, so `within(d, noneOrAll(a, b))` is not folded: it becomes a step of its own that completes when it activates. The timeout can never fire and the guard is not applied (an `a` alone, followed by the next step's event, still advances). The form has no effect, while the same step without `within` is a guard.
  3. The existing test `PatternDSLSequenceWithinTest.withinStepMatchesImmediatelyOnActivation` inserts only the next step's event and asserts the rule fired. It would pass unchanged if the step were removed, and its comment says it checks that a timed gate true at activation advances.
- **Evidence:** `LogicGate.activate` and `ViewPatternBuilder` (`hasPositiveTrigger`, `rewriteRevertingGateSteps`, `matchesOnActivation`, `validateActivationMatching`), and the test as committed. `matchesOnActivation` is true for `noneOrAll(a, b)`, for `or(noneOrAll(a, b), c)` and for `oneOf(noneOrAll(a, b), c)` (an XOR with exactly one child that matches at activation), and false for `and(a, noneOrAll(b, c))` and `oneOf(a, b)`.
- **Fix:** Rule C8 is withdrawn and keeps its number, as C3 did. It is removed from every list of rules the circuit builder implements or tests; Plan 2.2 states the defined behaviour; Breakdown 2.2a's activation-order test uses a `TimeoutTimer` again, and 7.10 has an accepted-form test in place of the rejecting one. Plan 4.6 gets the DSL rule: `ViewPatternBuilder` rejects `within(d, step)` when `matchesOnActivation` is true for the wrapped step, in the structural checks on the steps as written, with `IllegalArgumentException` and a message that says to write `within(d, and(guard, step))`. Breakdown 4.6c implements it, renames the existing test `withinAroundAStepThatMatchesOnActivationIsRejected` and rewrites it to expect the rejection, and tests each rejected and accepted form. Breakdown 7.10 no longer touches `PatternDSLSequenceWithinTest`, and says again that no `PatternDSLSequence*Test` changes.

---

## Objective 3: Can the documents be followed mechanically?

### Mechanical checks that passed

- The Breakdown has 66 `###` chunks. Every `Plan` reference names an existing Plan section, every gate code is one of G1-G11, and every chunk id in a `Depends on` field exists.
- The chunk-id dependencies contain no cycle. The Parallelism Map lists all 66 chunks once, and each is in the earliest wave its dependencies allow.
- The Breakdown's document order matches the Plan's "Implementation Order" phase by phase.

The findings below are what the checks did not pass.

### Dry-run of six chunks

Each row is a decision the chunk, its Plan section and the Instructions leave open. "See" points to the finding with the fix; rows without one carry their fix here.

**Chunk 1.2**

| # | Open decision | Fix |
|---|---|---|
| 1 | Which evaluation method to call: the Plan sketch and the PR disagree | See DOC-1 |
| 2 | Type of the new field, and whether it is final: step 3 says "initially null", step 4 assigns it in the constructor, Plan 6.11 says final | Step 3: "`private final ContextEntry betaContextEntry`, null when `!hasDeclarations`" |
| 3 | What to do when `hasDeclarations` is true and the constraint is not a `BetaConstraint` (today an `IllegalStateException` at evaluation, PR `DynamicFilter.java:95`) | Step 4: "throw `IllegalArgumentException` from the constructor" |
| 4 | Whether one context can be shared by all left tuples (the filter is node-level) and whether to release the tuple after use | Add: "The context is updated from the adapter's anchor tuple before every test, so sharing is safe. After the adapter loop, call `betaContextEntry.resetTuple()` so the filter does not retain the last tuple." |
| 5 | The inner allocation in `CombinedConstraint` | See ACC-10 |
| 6 | The check says "ZERO `new` calls"; the method keeps `throw new IllegalStateException` | Check: "no `new` outside a `throw`" |

**Chunk 2.1b**

| # | Open decision | Fix |
|---|---|---|
| 1 | Parameter type of `consume`: Plan 2.1 uses `int signalBitIndex`; chunk 6.5 runs first and changes the abstract method to `long signalBitMask` | See DOC-4 |
| 2 | Body of the non-indexed `consume(SequenceMemory, ValueResolver)`, which is abstract in `SignalProcessor` | See ACC-2 |
| 3 | How `output` is set: a final constructor argument, or the original's setter. The gate and its counter refer to each other | Add: "construct the gate, then the counter with `output` as a final constructor argument, then pass the counters to the gate (DES-11, DES-14)" |
| 4 | Whether to restore the original's second constructor taking `ConstraintTypeOperator` (orig `ConditionalSignalCounter.java:23-44`). G5 step 5 says stop when something the original had is removed and the Plan does not say "remove" | Plan 2.1: "The `ConstraintTypeOperator` constructor is not restored; callers pass a `LongPredicate`." |
| 5 | `NONE` (`c == 0`) can never match, because the predicate is evaluated only after an increment | Plan 2.1: "restore `ONE` and `ANY` only; absence is expressed with `not()`" |
| 6 | Which failure call: Plan 2.1 uses `memory.getSequence().fail(memory, vr)`; the Plan 1.4 sketch uses `memory.getSequencer().fail()`, and `Sequencer` has no `fail` in the PR | Delete the `ConditionalSignalCounter` lines from Plan 1.4; see DOC-9 item 1.4a |
| 7 | Accessor names on `SequenceMemory`: chunk 2.1a says "add accessors" | 2.1a: name them `getCounterMemories()`, `isCounterMatched(int)`, `setCounterMatched(int, boolean)`, `resetCounterMemory(int)` |
| 8 | G3 asks for a before/after dispatch count on a new file | State the expected result in the chunk: "two virtual calls in `consume`: `constraint.test` and `output.consume`" |

**Chunk 2.3a**

| # | Open decision | Fix |
|---|---|---|
| 1 | What "reset" means | See DES-8 |
| 2 | Where the 64 bound is enforced | See DES-8 |
| 3 | What to do with the constructor's `counterMemories` parameter and the combined sizing at PR `Sequence.java:262` | Add step: "delete the `boolean[]` allocation; the parameter is handled in 2.1a" |
| 4 | Step 4 is conditional on chunk 6.6, which cannot compile | See DES-10 |
| 5 | G5 is listed, but this is a representation change with no original capability to compare | Remove G5 from this chunk and from 2.3b |

**Chunk 3.3b**

| # | Open decision | Fix |
|---|---|---|
| 1 | Implement the interface or extend `DefaultController` | See DES-1 |
| 2 | Where `completeSequence` lives: the Plan says "a static utility or ... on `Sequence` itself" | "`static void complete(...)` on `Sequence`" (corrected design) |
| 3 | Which chunk gives `DefaultController.end()` the two-path logic. The Plan says it "needs" it; no chunk does it, and 3.3b's Files field is "new inner class" | Add to 3.3b: "Files: also `DefaultController`. Step: `DefaultController.end()` calls `Sequence.complete()`" |
| 4 | Who pushes the root | See DES-5 |
| 5 | `restart()` and the count reset | See DES-2 |
| 6 | Whether `Predicate<SequenceMemory>` is allowed: Hard Rule 7 bans `Predicate<T>` and lists an exception for `Consumer<SequenceMemory>` only, and the Instructions put `controller.next` on the hot path | Hard Rule 7: extend the exception to "`Predicate<SequenceMemory>` on `LoopController`, evaluated once per completed pass" |
| 7 | Whether the callbacks are called | See DES-6 |

**Chunk 3.4**

| # | Open decision | Fix |
|---|---|---|
| 1 | Order in `restart()` | See DOC-7 |
| 2 | How `end()` is reached and what a modifier may do in it | See DES-3 |
| 3 | Whether to change `TimeoutController`, which is not in the Files field | See DES-4 |
| 4 | Constructor shape, and how a modifier is told apart from a primary. The original took `SequenceController...` | "`CompositeController(DefaultController primary, TimeoutController... modifiers)`" |
| 5 | Whether a deadline on a loop covers one pass or all of them | Plan 3.4: "the deadline covers the whole loop; a veto restart re-arms it" |
| 6 | The test class is named under Verify and missing from Files, with no cases listed | Files: add `TEST/PhreakSequencerCompositeControllerTest.java`. Cases: completes within the deadline over three passes; deadline expires during pass two and the sequence fails; veto during pass one re-arms |

**Chunk 6.1b**

| # | Open decision | Fix |
|---|---|---|
| 1 | What changes in `AlphaAdapter`: it iterates filters, not adapters, and filter iteration is chunk 6.13a | See DOC-5 |
| 2 | What "flat arrays instead of linked lists" in `SequenceNodeMemory` means before 6.13a exists | See DOC-5 |
| 3 | Where "adapter activation/deactivation calls" are: they are in `Sequence.java` (PR `Sequence.java:313-347`), which is in neither 6.1a's nor 6.1b's Files | See DOC-2 |
| 4 | What replaces `filter.getSignalAdapters().isEmpty()` at PR `SequenceNode.java:286` and `Sequence.java:344` | 6.1a: "add `boolean hasAdapters()` to `DynamicFilter`; replace both call sites" |
| 5 | What an adapter's index within a filter is, and the capacity | See DES-12 |

### Findings

#### DOC-1 — The Plan 1.2 sketch calls the wrong evaluation method with the wrong arguments

- **Severity:** CRITICAL
- **Location:** Plan 1.2 (Design block); Breakdown 1.2 step 5; Instructions G6
- **Problem:** The sketch reads `betaContextEntry.updateFromTuple(anchorTuple); return betaConstraint.isAllowedCachedRight(factHandle, betaContextEntry);`. The PR calls `ctx.updateFromTuple(valueResolver, anchorTuple)` and `betaConstraint.isAllowedCachedLeft(ctx, factHandle)` (PR `DynamicFilter.java:92-93`). `isAllowedCachedRight` evaluates a tuple against a cached right-hand fact, which is never set here, and `CombinedConstraint.isAllowedCachedRight` throws `UnsupportedOperationException`. G6 tells the implementer to match the sketch line by line.
- **Evidence:** Confirmed.
- **Fix:** Replace the two sketch lines with `betaContextEntry.updateFromTuple(valueResolver, anchorTuple); return betaConstraint.isAllowedCachedLeft(betaContextEntry, factHandle);`.

#### DOC-2 — Three chunks leave the build broken (known issue 8 and two more)

- **Severity:** MODERATE
- **Location:** Breakdown 3.1a, 6.1a, 6.5; Breakdown line 3; Instructions G1
- **Problem:** The Breakdown promises that the codebase compiles and tests pass after every chunk, and G1 requires it.
  - *3.1a* adds four abstract methods to `SequencerMemory`. `SequencerMemoryImpl` in `drools-core` does not implement them until 3.1b. The chunk's check compiles `drools-base` only.
  - *6.1a* says "drools-core will NOT compile yet". It also cannot compile `drools-base`: `Sequence.java:327-328,341-345` call the list API that the chunk removes, and `Sequence.java` is not in its Files.
  - *6.5* changes an abstract method of `SignalProcessor`. Its Files omit `TerminatingSignalProcessor.java` and `VetoSignalProcessor.java`, which implement it, and the tests that call `consume(int, ...)` directly.
- **Evidence:** Confirmed.
- **Fix:** Merge 3.1a and 3.1b into one chunk "3.1 — sub-sequence stack" (files: both; check: `drools-base` and `drools-core` compile and existing tests pass), followed by the new 3.1c from DES-5. Merge 6.1a and 6.1b into one chunk and add `SRC_SEQ/Sequence.java` to its Files. Add the two processors and "test sources that call `consume(int, ...)`" to 6.5's Files. Update the Parallelism Map: waves 3-4 and 7-8.

#### DOC-3 — Step tests need a factory that is only finished in a later chunk; chunk 3.9 is not Plan 3.9

- **Severity:** MODERATE
- **Location:** Breakdown 3.8, 3.2b, 3.6, 3.7, 3.9
- **Problem:** A `Sequence` builds its steps from `StepFactory` objects (PR `Sequence.java:58-65`). Chunk 3.8 adds a four-way `createStep` switch before three of the four step classes exist, so it cannot reference them. Chunk 3.9 completes the switch and depends on 3.2, 3.6 and 3.7. The tests in 3.2b, 3.6 and 3.7 need `Step.of(Sequence)`, `Step.of(Consumer)` and `Step.of(Sequence, Consumer)` to put those steps in a sequence, and those arrive in 3.9. The tests cannot be written when their chunks say.

  Separately, chunk "3.9" implements part of Plan 3.8, while Plan 3.9 (failure chain) is implemented by chunk 3.8. G9 asks whether "all breakdown chunks for this phase" are done, by id.
- **Evidence:** Confirmed.
- **Fix:** 3.8 adds the enum and a switch with the `LOGIC_CIRCUIT` case and a throwing default. Each of 3.2, 3.6 and 3.7 adds its own `case` and its own `Step.of(...)` overload (add `SRC_STEPS/Step.java` to their Files). Delete chunk 3.9 and change 7.3's dependency from 3.9 to "3.2, 3.6, 3.7". Split chunk 3.8 into "3.8 — Step interface and StepFactory" and "3.9 — failure handling" so ids match the Plan, subject to DOC-10 item 1.

#### DOC-4 — Chunk 6.5 runs before Phase 2, but the Plan says Phases 1-3 use the old signature

- **Severity:** MODERATE
- **Location:** Plan 6.5 (warning paragraph and "Before (Phases 1-3 use this)"), Plan "Implementation Order"; Breakdown 6.5, 2.1b, 1.1a
- **Problem:** The Implementation Order and the Breakdown both place 6.5 in Phase 6a, before Phase 2. Plan 6.5 says it "modifies ... all implementations written in earlier phases" and lists `ConditionalSignalCounter` as an affected class, which does not exist until 2.1b. Plan 2.1 then defines `consume(int signalBitIndex, ...)`, which no longer overrides anything.
- **Evidence:** Confirmed.
- **Fix:** Plan 6.5: delete "Phases 1-3 use this" and the `ConditionalSignalCounter` row; add "Phase 2 and later are written against `long signalBitMask`". Plan 2.1: change the parameter to `long signalBitMask` and pass it through. Plan 1.1 is written before 6.5 and stays on `int`; 6.5 converts `index1`-`index4` to masks, as its table already says.

#### DOC-5 — Chunks 6.1b and 6.13a overlap, and 6.1a removes a base class 6.1b still needs

- **Severity:** MODERATE
- **Location:** Breakdown 6.1a step 1, 6.1b steps 1-2 and check, 6.13a step 1
- **Problem:** 6.1a step 1 removes the linked-list base class from `DynamicFilter` as well as `SignalAdapter`. `SequenceNodeMemory` holds `LinkedList<DynamicFilter>[]` (PR `SequenceNode.java:198`), which needs that base class. 6.1b step 2 then says to "store flat arrays instead of linked lists" and its check says "no `LinkedList` imports remain", which is the work 6.13a step 1 describes ("Replace `LinkedList<DynamicFilter>[]` with ..."). The implementer of 6.1b has to invent an interim filter structure or do 6.13a early.
- **Evidence:** Confirmed.
- **Fix:** 6.1 (merged, DOC-2) changes adapters only: "Remove the linked-list base class from `SignalAdapter`. `DynamicFilter` keeps its base class until 6.13a." Delete 6.1b steps 1-2 and its `LinkedList` check; the check becomes "no `getNext()` on a `SignalAdapter`". 6.13a keeps the filter list replacement and removes `DynamicFilter`'s base class.

#### DOC-6 — The benchmark and the zero-allocation test are scheduled after the work they are meant to gate

- **Severity:** MODERATE
- **Location:** Plan 5.5 ("Baseline"), 6.14; Instructions G10; Breakdown 5.5, 6.14a
- **Problem:** Plan 5.5 says to measure the PR before restoration and that a regression blocks a phase. Chunk 5.5 depends on "ALL previous phases complete", so no baseline can be taken and G10 ("run benchmarks ... if they exist") has nothing to run for Phases 1-7. Chunk 6.14a waits for Phases 1-3. Throughput is the stated goal and nothing measures it until the end. Chunk 5.5's check "No benchmark < 80% of simplest case" is not in the Plan and contradicts "each phase must be ≥ baseline". The Plan also leaves the benchmark's module open ("a dedicated `drools-benchmarks` module or ... `drools-test-coverage`").
- **Evidence:** Confirmed.
- **Fix:** Add two chunks at the very start, with no dependencies: "0.1 — benchmark harness and PR baseline" (the five Plan 5.5 measurements, numbers recorded in a file the later gates read) and "0.2 — `ZeroAllocationTest` for the alpha path on the PR base". Name the module in Plan 5.5. Extend 0.2's test in 1.2 (beta path), 2.1c (counter) and 3.2b (sub-sequence). G10 becomes: "run chunk 0.1's benchmarks and chunk 0.2's test; report each number against the recorded baseline; any throughput below baseline or any allocated byte fails". Chunk 5.5 becomes the final run and the Plan 5.4 table check; delete the 80% line.

#### DOC-7 — Plan 3.4 contradicts itself on the order in `restart()` (known issue 6)

- **Severity:** MODERATE
- **Location:** Plan 3.4 (code sketch, and "Why `start()`/`restart()` runs primary first"); Breakdown 3.4 step 4
- **Problem:** The sketch runs modifiers first in `restart()` and primary first in `start()`. The rationale and chunk 3.4 step 4 say primary first for both. The rationale's reason is that a timer scheduled before activation "would reference stale state"; the job context holds only the memory reference (PR `Sequence.java:418`), so there is no state to go stale. The opposite order has a real reason: activating step 0 can complete the sequence synchronously (an `ActionStep` first, or a gate that is true when empty), and a timer armed afterwards belongs to a finished run.
- **Evidence:** Confirmed.
- **Fix:** Modifiers first in both, as in the corrected design. Replace the rationale paragraph with: "Modifiers arm before the primary activates step 0, because activation can complete the sequence synchronously and the deadline must already exist to be cancelled." Chunk 3.4 step 4: "`start()`/`restart()`: arm modifiers, then primary."

#### DOC-8 — 32 Plan sections have no `Instructions` field (known issue 9)

- **Severity:** MODERATE
- **Location:** Plan 5.2-5.5, 6.2-6.19, 7.2-7.11; Instructions "Enforcement Model"
- **Problem:** Counted by script: 58 numbered Plan sections, 32 without the field. For those, the Instructions make all of P1-P15 apply, including to documentation-only chunks.
- **Evidence:** Confirmed.
- **Fix:** Add these fields.

  | Section | Instructions |
  |---|---|
  | 5.2 | P2, P9 |
  | 5.3 | P3, P10 |
  | 5.4 | P1, P2, P3, P4 |
  | 5.5 | P1, P2 |
  | 6.2 | P6, P15 |
  | 6.3 | P6 |
  | 6.4 | P3, P10 (analysis only) |
  | 6.5 | P1, P2, P4, P6 |
  | 6.6 | P8, P9 |
  | 6.7 | P10, P15 |
  | 6.8 | P7, P8, P14 (reversion and timers kept) |
  | 6.9 | P2 |
  | 6.10 | P9, P11 |
  | 6.11 | P6 |
  | 6.12 | P1 |
  | 6.13 | P1, P4, P5, P6, P10 |
  | 6.14 | P1 |
  | 6.15 | P8, P9 |
  | 6.16 | P7 (analysis only) |
  | 6.17 | P2 (analysis only) |
  | 6.18 | none: documentation only |
  | 6.19 | P3, P14 (analysis only) |
  | 7.2 | P1, P6, P15 |
  | 7.3 | P6, P11, P15 |
  | 7.4 | P15 (see DOC-10 item 3) |
  | 7.5 | P14 and Hard Rule 4 |
  | 7.6 | P1, P6 |
  | 7.7 | P1, P6 |
  | 7.8 | P15 |
  | 7.9 | P6 |
  | 7.10 | P1, P15 |
  | 7.11 | none: documentation only |

  Change the Enforcement Model sentence to: "If the field says 'none', no principle check is required for that section."

#### DOC-9 — Gates that depend on judgement, with mechanical replacements

- **Severity:** MODERATE
- **Location:** Instructions Part 2; Breakdown `Gates` fields
- **Problem and fix, per gate:**

  | Gate | What depends on judgement | Mechanical replacement |
  |---|---|---|
  | G1 | "All existing tests" names no command; the Breakdown uses `mvn compile -pl ...` where the repository's `CLAUDE.md` says `make dev` | "Run `make dev`. Run the sequencing suite: every class under `TEST/` plus `PatternDSLSequence*Test`. Report the totals. `git diff --stat` shows no deleted test file, and the added lines contain no `@Ignore` or `@Disabled`." |
  | G2 | Step 1 ("ask: does this allocate?"); step 2 "or justified"; step 4; callees are not inspected (ACC-10); "hot path" is not a list | "For each modified method on the Plan 6.15 list, and each method it calls that is not on the list: zero `new` outside a `throw`; zero `->` or `::` in a method body; zero enhanced `for` over a non-array; zero calls that pass a primitive to a parameter of type `Object` or a type variable. Then chunk 0.2's test passes." |
  | G3 | "If you added one, justify it" | "Count call sites that invoke an interface method or a non-final method of a non-final class in each modified hot-path method, before and after. After ≤ before, unless the chunk states the expected count." Add the expected count to chunks 2.1b, 3.4, 4.7 and 6.5. |
  | G4 | All of it: 17 open questions per chunk | "Perform each 'Code review: ... (Dim N)' check in the chunk's Verify list and report its result. A chunk with none has no G4." The Breakdown's notation promises a `Dims:` field that no chunk has; either add it or delete the notation line. |
  | G5 | "Same inputs, outputs and edge cases"; "write one sentence" | "Port the original's test class for this capability to the PR API and run it. List every assertion that had to change and the Plan sentence that authorises the change." Name the class in each chunk (DOC-13). |
  | G6 | "Is the deviation an improvement?" | "List each signature, field type and call order in the Plan sketch as same or different. Each 'different' cites a Plan sentence. Then search the diff for `@param`, `@return`, `Optional<`, new `interface` and new `enum` declarations; each hit cites the Plan section that asks for it." |
  | G7 | "Did you accidentally revert any?" | "Run `GatesTest`, `VetoSignalProcessorTest`, `PhreakSequencerNotStepTest`, `PhreakSequencerAbsentOneOfNoneOrAllStepTest`, `PhreakSequencerTimeoutTest`, `SequenceCloneTest`, `CircularArrayListTest` and `PatternDSLSequence*Test`. Search the diff's removed lines for `deliveryEpoch`, `registrationEpoch`, `thisStepIndex`, `statusCanRevert`, `clearInputBit`, `notifyRuleLinkSegment`, `& mask`, `setStreamMode`; each hit is matched by an added line or by the chunk's instructions." |
  | G8 | "Write end-to-end tests" is a task, with no command or count | "Each capability restored in the phase has a test that drives it through `session.insert`; name it. Run the G1 suite." |
  | G9 | Always passes: Comparison section 4 already says "Covered" in every row | "List the commit of every chunk in the phase." |
  | G10 | "If they exist" makes it empty until the end | See DOC-6 |
  | G11 | "Hardware register file or enterprise service layer?" | "(a) List methods in the diff whose body is one call that passes the method's own parameters unchanged; each must implement an interface method. (b) Every instance field in a touched class is final or on the Plan 6.11 mutable list. (c) `javap -c` size of each hot-path method is at most 325 bytes, HotSpot's `FreqInlineSize`." P8's "<500 bytes of machine code" cannot be checked statically; use (c). |

  Four more problems with the gates as a set.
  - The Instructions say every chunk runs G1 to G7 in order, and also that a chunk runs the gates in its `Gates` field. Most chunks list fewer. State that the chunk's list governs.
  - No chunk schedules the per-phase gates G8, G9 and G11. An implementer working one chunk at a time never runs them. Add a last chunk "Phase N gate" to each phase.
  - Gate steps and Verify lines say "grep". In this workspace a hook blocks `grep` on Java sources. Say "search (IDE text search, or `grep` where allowed)".
  - Chunk gate lists that do not fit the chunk: 3.5 edits `DefaultController` on the transition path with no G2; 2.3b edits `ConditionalSignalCounter.consume` with no G2; 3.2b changes `Sequencer` with no G7; 5.1 and 5.2 have no G1; 1.4a (see below) lists G3 for a change with no caller.
  - *Chunk 1.4a:* nothing in the PR calls `memory.getSequencerMemory().getSequencer()` (IDE search for `getSequencer()` finds the declarations and five uses in `SequenceNode`, none through a `SequenceMemory`). Step 4 has no caller to update, and with DES-11 none appears later. Delete the chunk, and replace Plan 1.4's caching design with its audit result: "no redirect found on the PR's hot path".
- **Evidence:** Confirmed.

#### DOC-10 — The Instructions forbid patterns that the Plan asks for

- **Severity:** MODERATE
- **Location:** Instructions G6 step 5, Hard Rules 3 and 7; Plan 3.8, 3.9, 6.9, 7.1-7.4; Breakdown 3.8, 6.9, 6.10, 7.4
- **Problem:** The Instructions outrank the Plan, so each of these stops an implementer.
  1. G6: "Extra interface where there's only one implementation → remove." Plan 3.9 restores `StepFailureHandler` with one implementation, `FailStackFailureHandler`. Nothing in the PR or the Plan calls `Step.onFail`: the PR's `Sequence.fail` does the work directly (PR `Sequence.java:164-171`). The restored chain would be dead code.
  2. G6: "Enum where a boolean or int works → revert" against Plan 3.8's `StepFactoryType`; "Builder pattern where a simple constructor works → revert" against Plan 7.1-7.3.
  3. Hard Rule 3 calls multi-line comments and diagrams noise. Chunk 7.4 adds a 20-line ASCII diagram, chunk 6.9 pastes a table as a comment, and chunk 6.10 documents a count in a comment.
  4. Hard Rule 7's exception list omits `Predicate<SequenceMemory>` (see the 3.3b dry-run).
- **Evidence:** Confirmed.
- **Fix:**
  1. Drop `StepFailureHandler` and `Step.onFail`. Plan 3.9 becomes: "Failure is `Sequence.fail()`, which stops the whole stack (corrected design). The original's handler chain had one handler that did the same." Remove chunk 3.8 steps 1 and 4.

     The original was checked for this (IDE search over its engine sources and sequencing tests). The handler field is initialised to the one singleton and has no setter, no constructor parameter and no subclass that assigns it (orig `AbstractStep.java:12`), so no other policy could be installed. The chain is reached from one of four failure sites: the whole-sequence timeout (orig `Sequence.java:432,441-445`). The per-step timeout, the delay timer and the counter call `Sequencer.fail`, which is empty (orig `LogicGate.java:394,402`, `ConditionalSignalCounter.java:93`, `Sequencer.java:61-64`). No test refers to it.

     What is worth keeping is the intent, a per-step choice of what a failure does. Record it without the interface: route all four failure sites through `Sequence.fail()`, which the original did not do, and add to Plan 3.9: "A per-step failure policy (for example, fail only the sub-sequence and let the parent continue) would be a `final int` on the step, switched on in `Sequence.fail()`. Not built until a second policy is specified."
  2. Add to G6 step 5: "except where the chunk's Plan section specifies the enum or builder".
  3. Put the lifecycle diagram, the call-site table and the depth count in `docs/`, and leave a one-line pointer in the code. Change the Files of 7.4, 6.9 and 6.10.
  4. As in the 3.3b dry-run.

#### DOC-11 — Traceability orphans

- **Severity:** MODERATE
- **Location:** Comparison section 4; Plan; Breakdown
- **Problem and fix:**

  | Orphan | Where it stops | Fix |
  |---|---|---|
  | Sub-sequence output slot and event history (Comparison 2.2) | No 3.2 item, no Plan phase | ACC-1 |
  | Output-side counters | No Plan design | ACC-2 |
  | `Sequencer.stop` stack walk (Comparison 2.2) | No Plan phase, no chunk | DES-5, new chunk 3.1c |
  | `DefaultController.end()` two-path logic (Plan 3.3 note) | No chunk | 3.3b dry-run row 3 |
  | Plan 1.4, the audit itself | Chunk 1.4a covers one cache with no caller | DOC-9 |
  | Plan 4.6 `aggregator(subsequence, onEnd)` | Chunks 4.6a-d cover sub-sequence, loop, counter and action | Add chunk 4.6e |
  | Plan 6.15, timer scheduling and reset factored out of `LogicGate` | Only 6.15a (`DynamicFilter`) exists | Add chunk 6.15b or delete the bullets |
  | Plan Test Strategy: `PhreakSequencerSubsequenceLoopTest`, `PhreakSequencerSubsequenceTimerTest`, "DelayFromMatchTimer + LoopController", "Beta constraint + counter" | No chunk | Add to 3.3c, 3.4, 2.2c and 2.1c respectively |
  | Original tests the Plan does not mention: `PhreakSequencerEventsMemoryTest`, `PhreakSequencerSequenceTimerTest`, `SequenceInRuleTest` | Neither restored nor declared dropped | State each in the Test Strategy |
  | Comparison 3.5 (comment and Javadoc items, including the 50-line `VetoSignalProcessor` Javadoc that Hard Rule 3 calls noise) | No traceability row, no chunk | Add a chunk that trims them, or delete 3.5 |
  | Restored NOR/NAND, delay timers and callbacks | No DSL surface in Plan 4.6; `predicateFor` supports four gate types (PR `KiePackagesBuilder.java:818-827`) | State in Plan 4.6 that these are engine-API only, or add chunks |
  | Comparison 4.3 row 3 says "KEEP" for `TimeoutController`; Plan 3.4 changes it | Table and Plan disagree | Row 3: "KEEP as a subclass; gains `arm()` (Plan 3.4)" |
  | Phase 6 and 7 chunks | Trace to the Plan only, by design | None needed; say so in Comparison section 4 |
- **Evidence:** Confirmed.

#### DOC-12 — Dependencies that are missing, not mechanical, or stale

- **Severity:** MINOR
- **Location:** Breakdown `Depends on` fields
- **Problem and fix:**
  - "Phase 1 complete", "Phase 2 complete", "All Phases 1-3 complete", "ALL previous phases", "all signal processor types exist": replace each with chunk ids. For 6.9: "2.1b, 4.7".
  - 7.1 (`LogicGate` builder) depends only on 6.11a, so the map puts it in wave 3, before counters (2.1c), delay timers (2.2b) and the reversion change (4.7) that the builder must expose. Add those three.
  - 7.5 has no dependency and renames `isLogicGateMatched`; later chunks and the Plan keep using the old name, and after 2.3a there is no `gateMatched` array for its table row to describe. Make 7.5 depend on 2.3a and delete the row, or drop the rename (Hard Rule 4).
  - 2.1a creates `boolean[] counterMatched` and 2.3b replaces it with a mask; 2.1d's reset code falls between them with no order against 2.3b. Have 2.1a create `long counterMatchedMask` directly and delete 2.3b. Plan 2.1 already mixes the two: its code says `boolean[] counterMatched` and its last paragraph says `counterMatchedMask`.
  - 2.3a depends on 2.1a without using anything from it. Remove.
  - 3.2b is titled as a test chunk and contains the production change to `Sequencer.populateSequences`, without which 3.2 cannot run (`sequenceMemories` is sized from it, PR `SequencerMemoryImpl.java:63`). Move the step to 3.2.
  - 3.7's test, if ported from the original, needs `LoopController` (3.3b). Add the dependency.
- **Evidence:** Confirmed.

#### DOC-13 — Test names, sketch identifiers and numbers that do not match the code

- **Severity:** MINOR
- **Location:** Plan Test Strategy, 2.1, 2.2, 3.2, 3.7, 4.4, 5.2, 6.1, 6.13, 7.1; Instructions P2, P9
- **Problem:**
  - The Plan says to restore `PhreakSequencerCounterTest`. The original's class is `PhreakSequencerSignalProcessorCounterTest`; the timer tests are in `PhreakSequencerSignalProcessorTimerTest`.
  - Sketch identifiers that do not exist in the PR: `Sequence.getFilterCount()` (3.2); `SequenceStep(parentSequence, childSequence)` against `AbstractStep(Sequence)` (3.7; PR `AbstractStep.java:27-29`); `getChildSequence()` and array-style `populateSequences` against the PR's list-returning static method (4.4; PR `Sequencer.java:38-41`); the timer and adapter signatures in DES-9 and DES-12; the constructor in ACC-12.
  - DSL names: Plan 4.6 and Comparison 2.5 write `sequence("name", step1, step2)` and say `sequence(...).within(duration)` "already exists". The PR's entry point is `sequence(SequenceStep... steps)` with no name, the whole-sequence deadline is `completeWithin(Duration)`, and `within(Duration, SequenceStep)` is the per-step form (PR `PatternDSL.java:1800,1943,1997`). Plan 4.6's backward-compatibility rule is written against signatures that do not exist.
  - The virtual-dispatch count is given as 3 (Plan Performance Principles item 2), 4-5 (Plan 5.2) and 3-5 (P2). None of the three counts `constraint.isAllowed` (an interface call per filter, PR `DynamicFilter.java:64`), `controller.next`, or `Step.deactivate`/`activate`.
  - Plan 5.1 ends "Every node: zero allocation. Verified." The tree includes `controller.next`, whose completion branch creates a tuple and a `TupleSetsImpl` (PR `SequencerMemoryImpl.java:125,139`), and step activation, which creates adapters, filters and timer jobs on first use (PR `Sequence.java:321`, `SequenceNode.java:283`, `LogicGate.java:239-241`).
- **Evidence:** Confirmed.
- **Fix:** Correct the two class names. Replace each sketch identifier with the PR's. Give one dispatch table in Plan 5.2 and have Principle 2 and P2 cite it. Plan 5.1: replace the last line with "Per-signal nodes, down to `LogicGate.consume` when the gate does not match, allocate nothing. A step transition and a completed sequence allocate as listed: ..." and scope P1 and chunk 0.2's test to signals that do not complete a sequence, plus a stated per-completion budget.

---

## Objective 4: What performance problems and bugs were missed?

The path read in both implementations: `AlphaAdapter.assertObject`, `DynamicFilter.assertObject`, `SignalAdapter.receive`, `LogicGate.consume`, `propagate`/`resetPrior`, the output processor, `Sequence.next`, the controller, step deactivate/activate, and `SequencerMemoryImpl.match`.

Areas checked and found sound, one line each:

- *64-input boundary.* A gate with exactly 64 inputs works in the PR: `allMatched` is all ones, `1L << 63` is the top bit, and `and`, `or`, `xor` and `xnor` are correct for it (PR `Gates.java:22-34`); 65 inputs are rejected (PR `LogicGate.java:59-63`).
- *Counter overflow.* The counter is a `long` incremented once per signal and the loop count is an `int` incremented once per completed pass. Neither can wrap in practice. The delivery epoch is a `long`.
- *Single-step sequences.* `start` activates step 0; the first match deactivates it, increments to 1, and completes (PR `Sequence.java:205-217`). Correct.
- *Re-entrancy inside `DynamicFilter`.* With the DSL's one-filter-per-pattern wiring (PR `KiePackagesBuilder.java:756,764`), a delivery can remove only the delivering adapter from that filter, and the captured `next` plus the epoch check handle that and a restart to the same step (PR `DynamicFilter.java:66-71`).

### Performance findings

#### PERF-1 — The gate predicate is one megamorphic call site; Plan 6.9 says it is inlined

- **Severity:** MODERATE
- **Location:** Plan 6.9 (table row `predicate.test()`), 5.2; PR `LogicGate.java:115`
- **Problem:** Plan 6.9 says the site is "megamorphic per JVM, BUT: each gate instance always uses the same predicate, so per-call-site it's monomorphic — inlined". HotSpot profiles a call site by its bytecode position, not by the receiver object that owns the field. Every gate executes the same `predicate.test(...)` instruction at `LogicGate.java:115`. `Gates::and`, `Gates::or`, `Gates::xor` and `Gates::xnor` are four different classes (PR `KiePackagesBuilder.java:820-823`), six once NOR and NAND are restored, and the DSL creates an AND leaf gate for every pattern (PR `KiePackagesBuilder.java:771-776`). A rule base that uses `or` and `and` together already gives the site two types; a third makes it an interface dispatch with no inlining, on every signal. The same applies to Plan 6.9's claim that `output.consume()` in `LogicGate` is "the only megamorphic site": `constraint.isAllowed` (PR `DynamicFilter.java:64`) and `output.consume` in `SignalAdapter` are shared sites too.
- **Evidence:** Measured (`sequencing-review-bench`, `gatePredicate`, ns per gate evaluation): one predicate class 2.24, two 2.83, four 4.52; the opcode switch below with four gate types 2.24. `-XX:+PrintInlining` with four classes reports `LogicCircuit$LongBiPredicate::test (0 bytes) failed to inline: virtual call` at `LogicGate::consume @ 38`; with one class the lambda and `Gates::and` are inlined.
- **Fix:** Give `LogicGate` a `final int op` and evaluate the built-in functions with a `switch`; keep the `LongBiPredicate` field for a `CUSTOM` op only.

  ```java
  boolean matched;
  switch (op) {
      case AND:  matched = current == allMatched; break;
      case OR:   matched = current != 0L; break;
      case XOR:  matched = current != 0L && (current & (current - 1)) == 0L; break;
      case XNOR: matched = current == 0L || current == allMatched; break;
      case NOR:  matched = current == 0L; break;
      case NAND: matched = current != allMatched; break;
      default:   matched = predicate.test(current, allMatched);
  }
  ```

  `current` is always a subset of `allMatched`, so the `& b` in `Gates` is not needed here. This removes one interface call per signal and satisfies P2, P3 and P15. Add it as a chunk in Phase 6a after 6.8, and correct the Plan 6.9 table: the three sites named above are shared by all instances and are profiled together.

#### PERF-2 — The DSL builds one single-input gate per pattern, doubling the gate work per signal in composite steps

- **Severity:** MODERATE
- **Location:** PR `KiePackagesBuilder.java:755-808`; not mentioned in the Plan
- **Problem:** For `and(A, B)` the builder creates a leaf AND gate for A, a leaf AND gate for B, and a parent gate whose inputs are the two leaves through two `LogicGateOutputSignalProcessor` objects. Each signal then runs `LogicGate.consume` twice, `resetPrior` once, and two extra virtual calls (leaf to output processor, output processor to parent). A gate can take filters directly as inputs: the engine supports `filterIndexes` of any length (PR `LogicGate.java:180-182`) and the original's tests wire two patterns into one gate (orig `PhreakSequencerSignalProcessorCounterTest.java`, `new int[] {0, 1}`). The leaf layer also consumes gate indexes, which matters for the 64 bound (DES-8). Plan 6.8 assumes "most signals do NOT complete a gate"; for a single-input leaf, every signal completes it.
- **Evidence:** Confirmed (structure). Measured (`sequencing-review-bench`, `leafGates`, ns per signal through `SignalAdapter.receive` for `and(A, B)`): 8.31 with a leaf gate per pattern, 2.98 with both patterns as direct inputs of one gate.
- **Fix:** In `buildStepGate`, when a composite's child is a plain pattern, add the pattern's filter and adapter index to the composite's own `filterIndexes` and `signalAdapterIndexes` and create no leaf. Keep a child gate only for a nested composite. Bit positions: direct filters first, then child gates. Add as a chunk after 2.3a, with the existing `PatternDSLSequenceCompositeTest`, `...OneOfStepTest` and `...NoneOrAllStepTest` as its check. Reword Plan 6.8's premise to "a multi-input gate usually does not match on a given signal".

#### PERF-3 — The inlining limit of 9 is out of date

- **Severity:** MODERATE
- **Location:** Instructions P9; Comparison Hard Rule 5; Plan Review Dimension 4, 6.10
- **Problem:** The documents state that HotSpot's `MaxInlineLevel` default is 9 and budget the design against it, concluding that the path is "at the JIT's inlining limit". The default was raised to 15 in JDK 14. On the JDKs this code base builds with, the path has headroom, and the limits that bind first are different: a megamorphic site is not inlined at any depth (PERF-1), and a hot callee larger than `FreqInlineSize` (325 bytecodes) is not inlined. Decisions already taken on the strength of "9" include Plan 6.6 and the caution about `CompositeController` in 6.10.
- **Evidence:** Confirmed. `java -XX:+PrintFlagsFinal -version` on this machine (Corretto 22.0.2): `MaxInlineLevel = 15`, `FreqInlineSize = 325`, `MaxInlineSize = 35`, `TypeProfileWidth = 2`. The `gatePredicate` inlining log shows the limit that binds in practice is the virtual call of PERF-1, not depth.
- **Fix:** P9 becomes: "Keep the per-signal call chain shallow and every hot method under 325 bytecodes. `MaxInlineLevel` is 15 on JDK 14 and later (9 before). No method may exist only to call another." Update Hard Rule 5, Dimension 4 and Plan 6.10 to match, and make chunk 6.10 record the depth with `-XX:+PrintInlining` output for the benchmark, not a hand count. Plan 6.10's list also omits `Sequence.next` as a level; the hand count is 10 with a counter.

#### PERF-4 — Beta-constrained steps evaluate once per left tuple with no index, and Plan 6.13 says nothing can be done

- **Severity:** MODERATE
- **Location:** Plan 6.13 Tier 4; PR `DynamicFilter.java:75-84`
- **Problem:** For a step whose constraint refers to the left tuple (`event.customerId == $c.id`), each event runs the constraint once for every left tuple waiting in that step. With 10,000 customers that is 10,000 evaluations per event, and it is the standard correlation pattern. Plan 6.13 Tier 4 says these "can't be statically indexed ... No change needed". The table cannot be static, but it can be maintained: this is how beta-node memories are indexed elsewhere in the engine. Dimension 10 asks for cost proportional to matches, not candidates.
- **Evidence:** Confirmed (the loop). Measured (`sequencing-review-bench`, ns per event, one matching tuple among N waiting, cheapest possible constraint): `betaFilterLinear` 5.5 / 189 / 76,462 for N = 1 / 100 / 10,000; `betaFilterIndexed` (open-addressing table keyed by the tuple value) 5.0 / 6.2 / 19.8.
- **Fix:** Replace Tier 4 with: "For a filter whose constraint is, or contains, an equality between an event field and a tuple value, keep its adapters in an open-addressing table keyed by the tuple-side value. The key is computed when the adapter is registered (step activation, cold). An event extracts its field once, probes, and delivers to that bucket only; remaining constraints are checked per delivered adapter. Filters without such a constraint keep the dense array (DES-12)." Mark it optional and gate it on the benchmark, like Tier 2. Add a chunk 6.13c depending on the merged 6.1.

#### PERF-5 — The Tier 2 index sketch boxes primitive fields on every event

- **Severity:** MODERATE
- **Location:** Plan 6.13 Tier 2 (`ConstraintIndex.lookup`); Breakdown 6.13b
- **Problem:** `Object value = fieldExtractor.getValue(handle.getObject())` returns a boxed value for an `int`, `long` or other primitive field, which is an allocation per event outside the small-integer cache and breaks P1. `value.hashCode()` throws on a null field. The sketch also assumes each filter's constraint is one equality; a multi-constraint step is a `CombinedConstraint` (PR `PhreakNodeFactory.java:193-196`), so the builder must pick one conjunct out of it and still evaluate the rest.
- **Evidence:** Confirmed from the sketch itself; there is no code to run. A method returning `Object` for an `int` or `long` field boxes, and `Integer.valueOf` caches only -128 to 127. The `betaFilterIndexed` benchmark (PERF-4) uses a `long`-keyed table and allocates nothing.
- **Fix:** Plan 6.13 Tier 2: "Index reference-typed fields (`String`, enums) through `getValue`, with a null check that returns the non-indexed mask. Index primitive fields with a second table keyed by `long`, read through the accessor's primitive getter. For a `CombinedConstraint`, index on its first equality-to-constant child; `DynamicFilter` still evaluates the full constraint for candidates." Add to 6.13b's check: "chunk 0.2's allocation test passes with an `int`-keyed index".

#### PERF-6 — `match()` allocates a `TupleSetsImpl` per completed sequence

- **Severity:** MINOR
- **Location:** PR `SequencerMemoryImpl.java:139`; Plan 5.1
- **Problem:** Each completion creates an empty `TupleSetsImpl` only to pass to `forceFlushLeftTuple`. The child tuple at line 125 is necessary; this object is not obviously so. Plan 5.1 lists the completion node as allocation-free.
- **Evidence:** Confirmed (the allocation). Traced: the argument becomes the segment cursor's source set (PR `SegmentCursor.java:66`) and is replaced when the cursor moves on (`SegmentCursor.java:137,148`). But `forceFlushLeftTuple` itself allocates a `SegmentCursor` (PR `RuleNetworkEvaluatorImpl.java:211`) and every node it evaluates allocates a `TupleSetsImpl` (`RuleNetworkEvaluatorImpl.java:400,531`); the engine's own `forceFlushPath` passes `new TupleSetsImpl()` the same way (`:201`).
- **Fix:** Reuse is withdrawn: it would remove one of at least four allocations per completion. What remains is the document correction: Plan 5.1 must list the completion path as allocating (child tuple, cursor, tuple sets), not as allocation-free (DOC-13).

#### PERF-7 — Restoring the unrolled switch should not put a switch in front of the one-target call

- **Severity:** MINOR
- **Location:** Plan 1.1; Breakdown 1.1a step 4
- **Problem:** See ACC-11. Every processor built today has one target.
- **Evidence:** Measured, and **withdrawn as a performance finding**. `outputDispatch`: PR 6.03 ns, switch 6.11 ns, the shape below 6.16 ns, all within the error of ±0.15 to ±0.25. The shape below is no faster than the switch; choose between them on readability alone.
- **Fix:** Chunk 1.1a step 4:

  ```java
  gate1.consume(index1, memory, vr);
  if (gate2 == null) return;              // common case first (P7)
  consumeRest(memory, vr);                // cold: 2-4 unrolled, loop for 5+
  ```

  and the same shape for `clearParentBit`. The fields stay final and the one-target path is one null check longer than today.

#### PERF-8 — Step transitions look up the filter through two interface hops per adapter, and keep two parallel adapter arrays

- **Severity:** MINOR
- **Location:** PR `Sequence.java:237-239,313-347`
- **Problem:** `activateSignalAdapter` and `deactivateSignalAdapter` each call `sequencerMemory.getActiveDynamicFilter(filterIndex)`, an interface call that forwards to the node memory (PR `SequencerMemoryImpl.java:143-146`), for every adapter on every step transition. `activeSignalAdapters` duplicates `signalAdapters` to record one bit of state per adapter, with a reference store on each activation and deactivation. `SignalAdapter.receive` reaches the slot list through `memory` on every signal (PR `SignalAdapter.java:54`).
- **Evidence:** Confirmed. Measured (`sequencing-review-bench`, activate and deactivate a two-adapter step): `stepTransitionPr` 8.8 to 9.6 ns, `stepTransitionAdapterHoldsFilter` 5.5 to 5.8 ns. The benchmark's `SequencerMemory` stub returns the filter from an array, which is cheaper than `SequencerMemoryImpl`, so the real gain is at least this.
- **Fix:** `SignalAdapter` gets `final DynamicFilter filter` and `final CircularArrayList<Object> data`, set when the adapter is first created, and a `boolean active` in place of the second array. Activation becomes `adapter.filter.addSignalAdapter(adapter)`. The node memory still tracks which filters are active. Add to chunk 6.11b, which already touches these fields. Satisfies P3 and P6.

### Bug findings

#### BUG-2 — A timer action that was queued before a match or restart fails the sequence afterwards

- **Severity:** CRITICAL
- **Location:** PR `LogicGate.java:329-341`, `Sequence.java:504-513`; Plan 2.2
- **Problem:** A timer job does not act directly; it queues an action for the session (PR `LogicGate.java:267-272`, `Sequence.java:450-454`). Cancelling the job afterwards does not remove an action already queued.

  *Per-step timeout.* The action for gate G is queued. Before it runs, an event matches G: the matched flag is set, the job is cancelled, the gate propagates, `resetPrior` clears the flag, and the step advances. The queued action runs, finds the flag false, and calls `Sequence.fail` (PR `LogicGate.java:337-340`), which deactivates the step the sequence has just reached and marks the sequence terminal. A sequence that met its deadline is silently dropped.

  *Whole-sequence deadline.* The action is queued. Before it runs, a veto restarts the sequence: `TimeoutController.start` cancels the old job and stores a new handle (PR `Sequence.java:414-420`). The queued action runs, sets the handle to null (PR `Sequence.java:508`), so the new job can no longer be cancelled, and fails the restarted run because its step is below the end.

  Plan 2.2 builds the delay timers on the same check.
- **Evidence:** Reproduced for both timers. `SequencingReviewReproducerTest.bug2_staleStepTimeoutActionDoesNotFailAnAdvancedSequence` (expected step 1, was 2) and `bug2_staleDeadlineActionDoesNotFailARestartedSequence` (expected step 0, was 2) fail on the PR code. The tests build the action a fired job would have queued and run it after the match or restart. The window is between a job firing on the timer thread and its action running on the session thread (`ReteEvaluator.addTimerAction` queues a propagation entry, PR `ReteEvaluator.java:109-118`). The PR's own pseudo-clock tests cannot reach it, because there a cancelled job never queues an action.
- **Carried into the merged code:** yes.
- **Fix:** Give `SequenceMemory` two counters and make each job context remember the value it was scheduled under.
  - `int stepEpoch`, incremented in `setStep` and `incrementStep`. `LogicGateTimerJobContext` gets `final int stepEpoch`. The action starts with `if (ctx.stepEpoch != memory.getStepEpoch()) return;` and no longer calls `clearJobHandle` before that check.
  - `int runEpoch`, incremented in `arm()` and `cancelDeadline()`. `SequenceTimerJobContext` gets `final int runEpoch`. The action starts with `if (ctx.runEpoch != memory.getRunEpoch()) return;`.

  Two `int` fields, one increment per step transition, nothing per signal. Add as a Phase 1 chunk with the test above for both timers; Plan 2.2 uses `stepEpoch` (DES-9).

#### BUG-1 — `AlphaAdapter` stops delivering when the delivery empties the next filter

- **Severity:** MODERATE
- **Location:** PR `SequenceNode.java:345-352`
- **Problem:** Active filters are per node and per object type (PR `SequenceNode.java:198,214-224`). Take two left tuples on a sequence whose step 0 is `or(A1, A2)` and whose step 1 is `A3`, all of one type. T2 has advanced to step 1; T1 is on step 0. The active list is `[F1, F2, F3]`. An event matches F1 and F3.
  1. The loop captures `next = F2` and delivers to F1. T1 advances: its adapters leave F1 and F2, both are now empty, and both are removed from the list (PR `Sequence.java:344-346`), which nulls their `next` pointers.
  2. The loop moves to F2, which has no adapters, then reads `F2.getNext()`, which is null, and ends.
  3. F3 is never asked. T2 does not see an event it was waiting for.

  The original has the same defect in a wider form (orig `SequenceNode.java:361`).
- **Evidence:** Reproduced. `SequencingReviewReproducerTest.bug1_eventReachesFilterListedAfterAnEmptiedFilter` fails on the PR code (expected step 3, was 2). The test uses step 0 = `or(F0, F1)`, step 1 = `F2`, step 2 = `F3`, with one tuple waiting on F3 and a second on step 0; one event matches F0 and F3.
- **Carried into the merged code:** yes, until chunk 6.13a replaces the list.
- **Fix:** Move chunk 6.13a (filter bitmask, with the mask re-read after each delivery as in DES-12) to Phase 1, since it depends only on the filter structure. Add the scenario above as its test.

#### BUG-3 — Stopping or failing a sequence leaves its whole-sequence deadline job scheduled

- **Severity:** MODERATE
- **Location:** PR `Sequencer.java:53-63`, `Sequence.java:164-171`, `SequenceNode.java:494-513`
- **Problem:** Only `TimeoutController.start` and `end` cancel the deadline. `Sequencer.stop` (left-tuple delete and update) and `Sequence.fail` (per-step timeout) do not. The job's context holds the `SequenceMemory`, which holds the `SequencerMemoryImpl`, which holds the left tuple (PR `Sequence.java:465`, `235`; `SequencerMemoryImpl.java:43`). Every deleted left tuple stays reachable until its deadline passes. With deadlines of hours and a high tuple turnover this is a steady leak. When the job does fire, the step check makes it a no-op.
- **Evidence:** Reproduced. `SequencingReviewReproducerTest.bug3_deletingTheLeftTupleCancelsTheDeadline` fails on the PR code: `getTimeToNextJob()` is still 10,000 after the tuple is deleted.
- **Carried into the merged code:** yes; Plan 3.4 moves cancellation into modifiers, which `stop` and `fail` do not call.
- **Fix:** `Sequence.abort()` cancels the deadline, and `stop` and `fail` go through it (corrected design in Objective 2).

#### BUG-4 — A left-tuple update restarts the sequence without clearing its matched facts

- **Severity:** MODERATE
- **Location:** PR `SequenceNode.java:480-487`, `Sequencer.java:47-51`, `Sequence.java:178-181`
- **Problem:** `doLeftUpdates` stops the sequence and starts it again on the same memory. `start` sets step 0 and activates; it does not call `clearData`. Slots written before the update survive. In a step `or(A, B)`, if A matched before the update and B matches after it, the consequence sees both variables bound, one of them from the abandoned run.
- **Evidence:** Reproduced. `SequencingReviewReproducerTest.bug4_leftTupleUpdateClearsMatchedFacts` fails on the PR code: slot 0 still holds the fact matched before the update. The existing `vetoDoesNotLeakStaleBindingFromAbortedAttemptIntoConsequence` covers the veto path, which does clear; nothing covers the update path.
- **Carried into the merged code:** yes.
- **Fix:** `Sequence.start()` calls `m.clearData()` before `controller.start`, as in the corrected design. Test: `or(A, B)`; insert A; update the left tuple; insert B; assert the A variable is null in the consequence.

#### BUG-5 — Withdrawn: the `LogicCircuitStep` guard cannot see a restart that returns to the same step

- **Severity:** none (withdrawn after verification)
- **Location:** PR `LogicCircuitStep.java:39-47`
- **Problem:** The guard compares the step index before and after each `gate.activate`. If activation of one gate restarts or loops the sequence back to the same index (a step-0 gate that is true when empty, under a veto or a loop), the nested start activates every gate of the step, the index is unchanged, and the outer loop goes on to activate the remaining gates again. `activateSignalAdapter` throws (PR `Sequence.java:314-316`). Unreachable with today's DSL; reachable once NOR/NAND and loops are restored.
- **Evidence:** Not reachable. For the guard to be fooled, a gate's activation must bring the sequence back to the same step index and then return. With a deterministic gate that cannot happen: the gate that was true at activation is true again on the nested activation, so the recursion does not return (`SequencingReviewReproducerTest.bug7_selfTriggeringStepIsRejectedBeforeItStarts` ends in `StackOverflowError`). A loop with a bounded count ends on a different index, which the guard sees. The DSL also rejects steps that can complete without an event (PR `ViewPatternBuilder.java`, `hasPositiveTrigger` and the leading/trailing checks in the `SequenceViewItem` branch).
- **Fix:** None. The real defect is the unbounded recursion, which is BUG-7.

#### BUG-6 — `clearInputBit` propagates a match without consulting the gate's timer

- **Severity:** MINOR
- **Location:** PR `LogicGate.java:148-150`
- **Problem:** `consume` and `activate` route a new match through `propagationTimer.matched` when a timer is set (PR `LogicGate.java:119-123,185-189`). `clearInputBit` calls `propagate` directly. With a `TimeoutTimer` this is harmless, because the step's deactivation cancels the job. With the restored delay timers, a gate that becomes true through an input reverting skips its delay.
- **Evidence:** Confirmed.
- **Fix:** Factor the three match sites into one `private void onMatched(memory, vr)` that sets the flag and chooses timer or `propagate`. Add to chunk 2.2a.

#### BUG-7 — An empty sequence fails at start with an array index error; a loop with no event-driven step never returns

- **Severity:** MINOR
- **Location:** PR `Sequence.java:58-67,178-181`; Plan 3.6, 7.10
- **Problem:** A `Sequence` with no step factories is accepted by the constructor (`clone()` relies on that, PR `Sequence.java:119`) and `start` reads `steps[0]`. Separately, once `ActionStep` and `LoopController` exist, a looping sequence made only of action steps, or whose only gate is true when empty, recurses through `next`, `end`, `start` until the stack overflows, with no event involved. Plan 7.10 lists cycle and bounds checks but neither of these.
- **Evidence:** Reproduced on the engine API. `SequencingReviewReproducerTest.bug7_emptySequenceIsRejectedBeforeItStarts` ends in `ArrayIndexOutOfBoundsException: Index 0 out of bounds for length 0` at session start. `bug7_selfTriggeringStepIsRejectedBeforeItStarts` wires a step-0 XNOR gate to `VetoSignalProcessor` (the PR-today equivalent of a loop whose only gate is true when empty; `LoopController` does not exist yet) and ends in `StackOverflowError`. Neither is reachable through the DSL today: `PatternDSL.sequence()` rejects zero steps, and `ViewPatternBuilder` requires every step to have a positive trigger (PR `ViewPatternBuilder.java`, `hasPositiveTrigger`, `validateActivationMatching`). The engine API, which the hand-wired tests and any restored step type use, has no such check.
- **Fix:** The public constructor throws `IllegalArgumentException` for zero steps; `clone()` uses a private constructor. Plan 7.10: add "a sequence with a `LoopController` must contain at least one step whose completion requires an event" and "no gate has zero inputs", and state that the existing DSL checks in `ViewPatternBuilder` (`hasPositiveTrigger`) must be extended to `ActionStep`, `SequenceStep` and the restored NOR/NAND gates, since they know only today's step types.

#### BUG-8 — `SequenceNodeMemory.reset()` discards filters while timers and adapters still refer to them

- **Severity:** MINOR
- **Location:** PR `SequenceNode.java:267-276`
- **Problem:** `reset` clears the tuple memory and nulls `filters` without stopping the sequences. A timer job scheduled before the reset still holds its `SequenceMemory`. When it fires, `fail` deactivates the step; `deactivateSignalAdapter` asks for the filter, gets a new empty one (PR `SequenceNode.java:278-285`), and calls `remove` for an adapter that is not in its list. `LinkedList.remove` for a node that is neither first nor last dereferences the node's neighbours (PR `LinkedList.java:177-178`), which are null or belong to the discarded list.
- **Evidence:** Reproduced, and narrower than first stated. The only caller is `ConcurrentNodeMemories.resetAllMemories` (PR `ConcurrentNodeMemories.java:57-69`), from `StatefulKnowledgeSessionImpl.reset()` (PR `StatefulKnowledgeSessionImpl.java:856-877`), the path the PR's pooled-session tests exercise. That method resets the agenda and then the timer service, and `PseudoClockScheduler.reset()` clears the job queue (PR `PseudoClockScheduler.java:138-143`), so a scheduled job does not survive: `SequencingReviewSessionResetTest.bug8_sessionResetDropsScheduledJobs` passes, as do the PR's `pooledSessionReuse*` tests. What remains is a job that fires on the timer thread between the node-memory reset and the timer-service reset. Its action then runs against the discarded filters: `bug8_deadlineActionQueuedBeforeAResetIsHarmless` fails with `NullPointerException` at `LinkedList.remove(LinkedList.java:177)`, as traced above.
- **Fix:** `reset()` first walks `leftTupleMemory` and calls `sequencer.stop` for each tuple's context object, then clears.

#### BUG-9 — Withdrawn: `match()` force-flushes the first path memory only

- **Severity:** none (withdrawn after verification)
- **Location:** PR `SequencerMemoryImpl.java:138-140`
- **Problem:** `smem.getPathMemories().get(0)` is flushed. If the segment has more than one path memory, the others are notified by the segment link but not flushed here.
- **Evidence:** Not a defect. A sequence node is never shared between rules, because `SequenceNode.equals` compares the `Sequence` by identity (PR `SequenceNode.java:126-137`), so its segment has more than one path memory only when the same rule has a subnetwork after the sequence. `notifyRuleLinkSegment` links every path memory of the segment (PR `SegmentMemory.java:196-212`), and the paths not flushed here are evaluated by the normal cycle. `SequencingReviewPathFlushTest` (sequence followed by a two-pattern `not`, with the subnetwork empty and matched; three rules over the same patterns; two anchors) passes all four cases.
- **Fix:** None.

#### BUG-10 — One event can advance one left tuple by two steps

- **Severity:** MODERATE
- **Location:** PR `DynamicFilter.java:33,45-48,61,66,76`; `SequenceNode.java:400-410` (as the fix commit left them)
- **Problem:** Found after the review. A delivery that completes a step registers the left tuple's adapters for the next step while the event is still being delivered (`Sequence.java:216-228`, `366-367`). The only guard against an adapter receiving the event that registered it is per filter: `addSignalAdapter` stamps the adapter with the filter's own `deliveryEpoch`, and `assertObject` increments that epoch when the filter is visited. An adapter registered on filter F1 during the delivery through filter F0 therefore passes F1's check, and if F1 accepts the event and is still to be visited, the tuple advances a second time on the one event. Three triggers:
  1. *A multi-input step.* Step 0 is `and(F0, F1)`. One left tuple completes it and moves on while a second, which holds one of the two inputs, stays; F0 and F1 stay linked ahead of the next step's filter F2. An event that passes F0 and F2 completes step 0 for the second tuple and is then delivered to it again through F2.
  2. *A beta-constrained step.* The filter tests each left tuple, so one tuple advances and another stays, with the same effect on the list order. A rule that correlates two consecutive steps of one type with its anchor is enough.
  3. *An event of two object types.* Step 0 is on a type and step 1 on its subtype. An event of the subtype is propagated to both object type nodes and so through two alpha adapters of the node, in two walks. The first advances the tuple and the second delivers the event again. One left tuple is enough.

  With alpha constraints, single-input steps and one object type the defect does not occur on the PR: every left tuple on a step advances on the same event, so the filter of an earlier step is always re-linked behind the filter of the later one.
- **Evidence:** Reproduced. In `SequencingReviewReproducerTest`, `bug10_oneEventAdvancesATupleByOneStepOnly`, `bug10_betaConstrainedStepDoesNotDoubleAdvance` and `bug10_eventMatchingTwoObjectTypesAdvancesOneStepOnly` each fail before the fix (expected step 1, was 2) and pass after it. `bug10_redeliveredEventIsNotSwallowedByAStaleStamp` guards the choice of mark: with the fact handle id as the mark it fails (expected step 2, was 1), because a waiting adapter's stamp equals the id of the same handle inserted again and the loop's early exit then also hides the event from every adapter behind it; with the propagation number it passes. After this fix the suite of Breakdown "Commands" printed `Tests run: 219` for `drools-model-compiler` and `Tests run: 60, Skipped: 1` for `test-compiler-integration`; with the third fix commit (BUG-11) the second figure is 78.
- **Carried into the merged code:** yes, and widened: see DES-50.
- **Fix:** On the PR, in the commit `[incubator-kie#7345] fix(sequencing): one event advances a tuple by at most one step`. The mark is per event and per node: `SequenceNodeMemory.deliveryEpoch` holds the propagation number of the insert being delivered and `-1` otherwise; `AlphaAdapter.assertObject` sets it, passes it to each `DynamicFilter.assertObject`, and clears it; `SequencerMemory.getDeliveryEpoch()` supplies it to `addSignalAdapter` at registration; `DynamicFilter` has no epoch of its own. The propagation number is the same for every object type one insert is delivered to and differs for every other delivery, including the same handle inserted again. On the event path the change replaces one increment per visited filter with one read and two stores per walk. The mark was changed again by the fix for BUG-11.

#### BUG-11 — A delivery that begins inside another delivery to the same node loses events, advances a tuple twice, or delivers to an adapter that has left its filter

- **Severity:** MODERATE
- **Location:** PR `SequenceNode.AlphaAdapter.assertObject`, `SequenceNodeMemory.beginDelivery`, `endDelivery` and `deliveryEpoch`; `DynamicFilter.assertObject` and `addSignalAdapter` (as the second fix commit left them)
- **Problem:** Found after the review, while settling open checks by test. In a session that is not thread-safe, an insert made from code that runs during a delivery (a step's output, a consequence reached through `match`, and from Plan 3.5 on a callback) is delivered before the insert returns, and so is a timeout action when the pseudo clock is advanced there. The second delivery runs inside the first, on the same node memory. The second fix commit assumed one delivery at a time:
  1. *The mark was one field, cleared when a delivery ended.* The inner delivery overwrote the outer event's propagation number and then set the field to `-1`. An adapter registered by the rest of the outer delivery was stamped `-1`, which is below every mark, so it received the outer event: a second step on one event (BUG-10 again). The same happened between the two walks of an event of two object types when the first walk had a delivery inside it.
  2. *The mark could not order two events.* The stamp was the propagation number of the delivery in progress and the test was equality. An adapter registered by an inner delivery carried the inner number and received the outer event when the outer walk reached its filter, although it was registered after the outer event's delivery began.
  3. *`delivering` was a flag per alpha adapter.* The inner delivery through the same alpha adapter cleared it and swept the emptied filters while the outer walk still held a reference into the list; the outer walk ended at the unlinked filter and the filters behind it never saw the outer event (BUG-1 again).
  4. *The adapter walk read its next adapter before `receive`.* When the `receive` removed that adapter (a nested delivery that advanced its tuple, or a timeout that failed its sequence), the walk went on to the removed adapter. Its sequence memory received the event after it had left the step; with a step index now equal to `steps.length` that is an `ArrayIndexOutOfBoundsException`.
- **Evidence:** Reproduced. Six tests in `SequencingReviewReproducerTest`, each failing on the second fix commit and passing on the third:
  - `bug11_filterEmptiedBeforeANestedDeliveryStaysLinkedForTheOuterDelivery`: expected 3 but was 2
  - `bug11_adapterRegisteredAfterANestedDeliveryDoesNotReceiveTheOuterEvent`: expected 2 but was 1
  - `bug11_adapterRegisteredAfterANestedDeliveryOfAnotherObjectTypeDoesNotReceiveTheOuterEvent`: expected 1 but was 2
  - `bug11_adapterRegisteredByANestedDeliveryDoesNotReceiveTheOuterEvent`: expected 3 but was 2
  - `bug11_adapterRemovedByANestedDeliveryDoesNotReceiveTheOuterEvent`: expected 1 but was 2
  - `bug11_adapterRemovedByATimeoutInsideADeliveryDoesNotReceiveTheEvent`: `ArrayIndexOutOfBoundsException: Index 2 out of bounds for length 2`

  After the fix the suite of Breakdown "Commands" prints `Tests run: 219` for `drools-model-compiler` and `Tests run: 78, Skipped: 1` for `test-compiler-integration`. Measured cost on a quiet machine: `betaFilterLinear` with 100 waiting left tuples 192 to 199 ns/op (about 3.5 percent); `leafGates` unchanged.
- **Carried into the merged code:** yes, without the correction: see DES-67.
- **Fix:** On the PR, in the commit `[incubator-kie#7345] fix(sequencing): deliveries that begin inside a delivery`. The node memory counts: `deliveryCount` rises by one for each event it begins to deliver, and that value is the event's mark; an adapter takes the next value of the same count as its stamp at registration (`SequencerMemory.getRegistrationStamp()`, `SequenceNodeMemory.nextRegistrationStamp()`, `SignalAdapter.registered(stamp)`), and an event reaches only adapters whose stamp is below its mark. The propagation number is used only to recognise the second walk of one insert through another object type, which gets the mark of the first (`lastEpoch`, `lastMark`). `beginDelivery(adapterIdx, epoch)` returns the mark, and `endDelivery(adapterIdx, outerEpoch, outerMark)` restores the delivery it began inside. `delivering[]` is a depth count, and emptied filters are swept when it returns to zero. `SignalAdapter.unregistered()` sets the stamp to `UNREGISTERED` (`Long.MAX_VALUE`), so an adapter that has left its filter fails the same test as one registered since the delivery began. An adapter that leaves its filter while an event is being delivered to that object type stays linked, retired, and is unlinked when the outermost such delivery ends (`DynamicFilter.removeSignalAdapter`, `sweepRetired()`; the filter shares the node memory's `delivering` and `pendingRemoval` arrays); one registered again meanwhile keeps its place. `DynamicFilter.assertObject` visits every linked adapter and delivers to those whose stamp is below the mark; it has no early exit and stores nothing in an adapter (BUG-12).

#### BUG-12 — After a walk restarts, an adapter that a nested delivery reached receives the outer event a second time

- **Severity:** MINOR today; MODERATE once a gate counts its inputs (Plan 2.1)
- **Location:** PR `DynamicFilter.assertObject`; `SignalAdapter.deliveredMark` (in the first form of the third fix commit)
- **Problem:** Found after the review, while bringing the documents into line with the third fix commit. In its first form the walk recognised an adapter it had already visited by `deliveredMark == deliveryMark`. The field holds one mark. A delivery inside the walk, through the same filter, writes its own mark on every adapter it visits, including adapters the outer walk has passed. When the outer walk then restarts from the first adapter (BUG-11, item 4), those adapters no longer carry the outer mark and receive the outer event again. The list order could not stand in for the field as that code was, because stamps were not unique: every adapter registered between two events had the same stamp. The field also cost a store in every adapter an event reached, on every delivery, for the sake of nested delivery.
- **Evidence:** Found by trace, then reproduced: `bug12_adapterReachedByANestedEventReceivesTheOuterEventOnce` in `SequencingReviewReproducerTest` failed on that code (expected 2 but was 3) and passes on the commit as it stands. Step 0 is `and(F0, F1)`; three left tuples, the second and third holding the input of F1. Event e1 passes F0. The walk delivers e1 to the first tuple's adapter, which stays, and then to the second's, which completes its step; the step's output inserts e2, which also passes F0. The inner walk writes the mark of e2 on the first tuple's adapter and advances the third tuple, removing its adapter. Back in the outer walk the adapter read as next, the third tuple's, is unregistered, so the walk went back to the first adapter; the first tuple's adapter carried the mark of e2, not of e1, and received e1 a second time. With the gates of the PR the second `receive` sets a bit that is already set, so only the data slot changes. With the counter of Plan 2.1 on that input it would count one event twice.
- **Carried into the merged code:** no: fixed on the PR before any counter exists.
- **Fix:** On the PR, in the third fix commit. Every registration takes a new stamp from the count that issues the marks (`SequenceNodeMemory.nextRegistrationStamp()`), so none equals a mark. `deliveredMark`, its accessors and the `registered` flag are removed; an adapter that leaves its filter is stamped `UNREGISTERED`. While a delivery to the filter's alpha adapter is in progress such an adapter is not unlinked: it is retired, and `endDelivery` has it unlinked (`sweepRetired()`) when the node memory's depth count for that alpha adapter returns to zero; one registered again meanwhile keeps its place. The walk therefore never loses its place and never goes back: it visits every linked adapter once and has one test, the stamp against the mark. Per adapter visited, against the second fix commit, nothing is added: the same load of the stamp, compare, branch and load of the next adapter, no store, and nothing more kept across the `receive`. What is added is paid elsewhere: an adapter registered on the filter since the delivery began is passed over where the second fix commit ended the walk; a registration and a removal each update the filter's `registered` count; and a delivery during which an adapter left a filter ends with one pass over the filters of that object type (Plan 1.6, "What the walk costs"). Two walks that unlinked at once were tried first and measured: one that read the next adapter's stamp before and after each `receive`, and one that kept the stamp of the last adapter visited in a local; each cost a filter whose adapters all receive about 0.2 to 0.35 ns per adapter.

### Defects in the original, and whether the Plan carries them into the merged code

| Original defect | Evidence | Carried by the Plan? |
|---|---|---|
| `nor` unsatisfiable, `nand` computes NOR | orig `Gates.java:9,11` | Yes, verbatim (ACC-3) |
| `DelayFromActivatedTimer` never releases a match | orig `LogicGate.java:249-251` | Yes, by a different route (DES-9) |
| `CompositeController.end` runs every controller's `end`, each of which pops and advances | orig `Sequence.java:321-325,285-289` | Yes, as a double `match()` (trace T7) |
| A counter's `NONE` predicate can never match | orig `ConditionalSignalCounter.java:79-82,101` | Yes (2.1b dry-run row 5) |
| A root gate's output counter is never reset | orig `LogicGate.java:149-164`, `179-185` | Yes, unless DES-11 is applied |
| A sub-sequence re-entered by a parent loop keeps its old loop count | orig `Sequence.java:241-243`, no reset | Replaced by a worse one: reset on every pass (DES-2) |
| Per-signal lambda in the counter | orig `ConditionalSignalCounter.java:65,71` | No: fixed by Plan 2.1 |
| `AlphaAdapter` and `DynamicFilter` loops end early after a removal | orig `SequenceNode.java:361`, `DynamicFilter.java:45` | Partly: BUG-1 remains |
| `Sequencer.fail` empty | orig `Sequencer.java:61-64` | No: the PR's `Sequence.fail` works; see DES-5 for sub-sequences |

---

## Objective 5: Is the code readable and maintainable?

Scope: the PR's engine code. Builders, naming and the lifecycle diagram are left to Plan Phase 7.

Sound, one line each:

- *Event arrival to step transition reads linearly.* `AlphaAdapter.assertObject`, `DynamicFilter.assertObject`, `SignalAdapter.receive`, `LogicGate.consume`, `propagate`, the output processor, `Sequence.next`, `DefaultController.next`: seven short methods, each calling the next, with no callbacks or indirection between them.
- *One responsibility per class holds for* `Gates`, `SignalAdapter`, `LogicCircuit`, `LogicCircuitStep`, the three output processors and `CircularArrayList`.

### Findings

#### READ-1 — The lifecycle has five exits in three classes, and "finished" is an unnamed comparison

- **Severity:** MODERATE
- **Location:** PR `Sequence.java:164-171,205-222,504-513`; `Sequencer.java:53-63`; `SequencerMemoryImpl.java:123`
- **Problem:** A sequence starts in the controller, advances in the controller, completes in `DefaultController.end` by way of `SequencerMemory.match`, fails in `Sequence.fail`, and stops in `Sequencer.stop`. `fail` and `stop` contain the same four lines. "Finished" is `step == steps.length`, written out at PR `Sequence.java:166,168,212,511` and `Sequencer.java:57,61`, and it means completed, failed and stopped alike. A reader cannot find the lifecycle in one place, and a new exit (a cancelled deadline, a popped stack) has to be added in each.
- **Evidence:** Confirmed.
- **Fix:** Two named exits on `Sequence`, `complete(...)` and `abort(...)`, as in the Objective 2 corrected design; `fail` and `stop` call `abort`. `SequenceMemory` gets `boolean isFinished()` and `void finish()` around the comparison and the assignment, and the six sites use them.
- **Principles:** touches P11, P12 and P15. Violates none: `isFinished()` is a one-line accessor on a concrete class, read at step transitions and in timer actions, never per signal; no allocation, no new dispatch.

#### READ-2 — `LogicGate` contains three copies of "the gate just matched" and two of "the gate just reverted"

- **Severity:** MODERATE
- **Location:** PR `LogicGate.java:117-123,148-150,183-189` (match); `125-137,151-155` (revert)
- **Problem:** The match sequence (set the flag, then timer or `propagate`) appears in `consume`, `activate` and `clearInputBit`, and the third copy differs (BUG-6). The revert sequence appears in `consume` and `clearInputBit`, and the two differ in whether `reversionOutput` is consulted. A reader has to diff the copies to learn whether the differences are intended; nothing says.
- **Evidence:** Confirmed.
- **Fix:** `private void onMatched(SequenceMemory, ValueResolver)` and `private void onReverted(SequenceMemory, ValueResolver)`, each called from all of its sites. `consume` becomes the ten lines in DES-13.
- **Principles:** touches P7, P8 and P9. Violates none: both are private methods of a concrete class, statically bound; `onReverted` moves cold code out of the hot method (P8); `onMatched` adds one level on the match branch only, and it has logic of its own, so it is not a redirect (P9).

#### READ-3 — The controller's behaviour is split between interface defaults and the class, and `next()` defaults to nothing

- **Severity:** MODERATE
- **Location:** PR `Sequence.java:177-194,196-228`
- **Problem:** `start` and `restart` are implemented as default methods of `SequenceController`; `next` and `end` are implemented in `DefaultController`. Reading `DefaultController` shows half of the state machine. `next` has an empty default body (PR `Sequence.java:189-191`): a controller that does not override it compiles and never advances, and `end` is the only method the compiler insists on.
- **Evidence:** Confirmed.
- **Fix:** The interface declares four abstract methods. `DefaultController` implements all four. Subclasses override what they change. This is the shape in the Objective 2 corrected design.
- **Principles:** touches P11 and P14 item 2 (the lifecycle readable in one class). Violates none: the call sites and dispatch are unchanged.

#### READ-4 — `PropagationTimer.matched()` has a comment that says it propagates and a body that does nothing

- **Severity:** MINOR
- **Location:** PR `LogicGate.java:214-217`
- **Problem:** The default method's comment reads "default: propagate immediately"; the body is empty. A timer that implements only `activated` swallows every match, which is the failure in ACC-4 and DES-9.
- **Evidence:** Confirmed.
- **Fix:** Make `matched` abstract in the interface. `activated` and `failed` keep empty defaults. Each timer then states what a match does.
- **Principles:** touches P15. Violates none: no change to dispatch; timers are off the signal path.

#### READ-5 — `SequenceMemory` is both the register file and the adapter wiring

- **Severity:** MINOR
- **Location:** PR `Sequence.java:313-347`
- **Problem:** `SequenceMemory` holds the registers (`gateMemory`, `gateMatched`, `step`, job handles) and also 35 lines that create adapters, look up node-level filters, register and unregister adapters, and remove empty filters from the node's active list. The second job reaches through `SequencerMemory` into `SequenceNodeMemory`. Plan 6.11's field audit and the P3 description of the class cover the first job only.
- **Evidence:** Confirmed.
- **Fix:** With PERF-8 (the adapter holds its filter), move activation and deactivation to two short methods on `SignalAdapter`, `activate()` and `deactivate()`; `SequenceMemory` keeps the `signalAdapters` array and the lazy creation. The "last adapter left, drop the filter from the active list" rule moves into `DynamicFilter.removeSignalAdapter`, next to the list it concerns.
- **Principles:** touches P3 and P6. Violates none: the change removes two interface calls per adapter per transition and adds none.

#### READ-6 — Members that nothing uses

- **Severity:** MINOR
- **Location:** PR `SequencerMemory.java:34-36`; `Sequence.java:253-263,349`; `AbstractStep.java:25`
- **Problem:** Each of these makes a reader look for a purpose that is not there.
  - `getChildSequenceMemory`/`setChildSequenceMemory`: set at PR `Sequencer.java:49`, read only by one test helper. The restored stack's `getCurrentSequence()` replaces it.
  - The `counterMemories` constructor parameter, used only for its length (PR `Sequence.java:262`).
  - The `ValueResolver` parameter of `resetLogicGateMemory`, never read (PR `Sequence.java:349-352`).
  - `AbstractStep.sequence`, assigned and never read.
- **Evidence:** Confirmed by IDE search for the first; by reading for the others.
- **Fix:** Remove the first in the merged chunk 3.1, the second in 2.1a, the third in 2.3a (one fewer argument pushed on every `resetPrior`), and the fourth in 3.8.
- **Principles:** touches P15. Violates none.

### Rejected

#### READ-7 — Rejected: split `SignalProcessor` into an input interface and an output interface

- **Severity:** MINOR
- **Location:** PR `SignalProcessor.java:24-31`
- **Problem:** `SignalProcessor` has two `consume` overloads, and every subclass supports one and throws `UnsupportedOperationException` from the other (PR `LogicGate.java:105-108`, `TerminatingSignalProcessor.java:39-42`, `LogicGateOutputSignalProcessor.java:38-41`, `VetoSignalProcessor.java:89-93`). Two types, one for gate inputs and one for gate outputs, would remove four throwing stubs and let the field types say which is which.
- **Rejected because:** a counter must be both (ACC-2), so the two types would have to be interfaces. `LogicGate.output` is the path's megamorphic site (Plan 6.9); an interface call there costs an itable search where the abstract class costs a vtable load, on every gate match. Performance wins (P2). Keep the abstract class; the builders in Plan Phase 7 make the wrong wiring unreachable.

#### READ-8 — Rejected: replace the `step` encoding with an explicit state enum

- **Severity:** MINOR
- **Location:** PR `Sequence.java:233`
- **Problem:** IDLE, ACTIVE, COMPLETED and FAILED are all encoded in one `int`, and the last two are indistinguishable. An enum field would make states explicit.
- **Rejected because:** it adds a reference field that every transition must keep in step with `step`, against P3 and G6 ("enum where a boolean or int works"). READ-1's `isFinished()` gives the readability without the field. If completed and failed ever need telling apart, use `steps.length` and `steps.length + 1`.
