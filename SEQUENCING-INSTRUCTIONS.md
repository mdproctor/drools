# Sequencing Engine: Implementation and Review Instructions

**Read order:** `SEQUENCING-COMPARISON.md` → `SEQUENCING-RESTORATION-PLAN.md` → this document → `SEQUENCING-WORK-BREAKDOWN.md`

`SEQUENCING-REVIEW-FINDINGS.md` is the record of the review whose findings these documents now incorporate. It is evidence, not instruction: where it and these documents differ, these documents govern.

This document defines the principles and verification gates. The other documents contain the detailed analysis and designs. Each principle and gate here has a code (P1, G1, etc.) that the other documents reference.

---

## Enforcement Model

This section governs how you apply the principles and gates below. Read it before anything else.

**Every principle (P1-P15) is a hard constraint, not a suggestion.** When implementing a chunk, you must verify your code against every principle listed in the `**Instructions:**` field of the Plan section that the chunk references. Every numbered Plan section has the field. If the field says "none", no principle check is required for that section. "Verify" means: re-read the principle, re-read your code, and confirm there is no violation. If you find a violation, fix it before proceeding. Do not rationalise violations ("it's only one allocation", "this branch order doesn't matter for small inputs", "this extra method level is fine"). The principles exist because these "small" deviations compound into measurable throughput loss.

**Every gate (G1-G11) is a mandatory checkpoint, not a recommendation.** When completing a chunk, you must pass through every gate listed in that chunk's `**Gates:**` field, in order, one at a time. The chunk's list governs: a gate it does not list is not run for that chunk. Each gate requires a concrete action (compile, search, count, read, diff — not "think about"). Where a gate says "search", use the IDE's text search, or `grep` where the workspace allows it. If a gate fails, stop and fix before moving to the next gate. Do not defer gate failures to "fix later." Do not combine gates or skip gates that "obviously pass." Execute each one.

**The correct mental model is a hardware verification pipeline.** Each principle is a design rule check (DRC). Each gate is a test point. A chip that fails one DRC does not tape out. Code that fails one gate does not commit.

**Common failure modes this model prevents:**

| Failure Mode | What Happens | Prevention |
|-------------|-------------|------------|
| "I'll handle it holistically" | Principles are acknowledged in aggregate but not checked individually | Each principle has a code (P1-P15). The referenced Plan section lists the codes that apply. Check each one. |
| "This is obviously fine" | A gate is skipped because the change "looks simple" | Gates are mandatory regardless of change size. A one-line change still passes through every gate its chunk lists. |
| "I'll verify at the end" | Verification is deferred to phase completion | Per-chunk gates run on EVERY chunk, not at phase end. Phase gates (G8-G11) run additionally at phase boundaries, as the last chunk of each phase ("Phase N gate" in the Breakdown). |
| "The spirit of the principle is met" | The letter is violated but the intent is claimed to be satisfied | Principles are concrete, not aspirational. P1 says "no `new`" — not "minimise allocation." There is no spirit to invoke. |
| "I'll add a comment explaining why this exception is needed" | A violation is documented instead of fixed | Comments do not exempt code from principles. If the code violates a principle, change the code. If the principle is genuinely wrong for this case, escalate to the project lead — do not self-approve exceptions. |
| "This is a different pattern that achieves the same goal" | A principle's specific pattern (bitmask, unrolled switch, register array) is replaced with a "cleaner" alternative | The specific patterns in the principles are chosen for measurable performance reasons. Alternatives must demonstrate equal or better performance on the same dimensions, not just equivalent correctness. |

**When in doubt, the hierarchy is:** Principles (this document) → Plan (design detail) → Comparison (findings). If two documents disagree, the one higher in this list wins. If a principle and a plan phase seem to conflict, the principle wins — the plan phase must be re-examined for a design that satisfies the principle.

---

# Part 1: Design Principles

Each principle is a one-line rule followed by a reference to where the full analysis lives.

## Hot Path

**The hot path** is the signal dispatch chain: `AlphaAdapter.assertObject → DynamicFilter → SignalAdapter → [Counter] → LogicGate → output → Sequence.next → controller.next → step deactivate/activate`. See Plan Phase 5.1 for the full annotated path. Every principle below applies most strictly to this path.

## P1 — Zero allocation on the hot path

No `new`, no lambdas, no autoboxing, no varargs, no string concatenation, no Iterator, no Stream. See Plan "Performance Principles" item 1 and Comparison "Hard Rules" items 1, 6, 7 for the full prohibition list with examples of what triggers each.

## P2 — Minimum virtual dispatch

Each interface/abstract method call is a potential vtable lookup. The hot path has a budget of 3-5 virtual dispatches (see Plan Phase 5.2 for the count). Do not add more without documenting which call sites are affected. See Plan Phase 6.9 for the monomorphic/bimorphic/megamorphic call site analysis.

## P3 — Register-indexed primitives over objects

State lives in `long[]`, `long` bitmasks, `int[]` — never in enum arrays, wrapper objects, or collections. See Plan "Performance Principles" item 3 and Phase 2.3 for the `matchedMask` design that replaces `boolean[]` with a single `long`.

## P4 — Bitmask arithmetic everywhere

Set membership, active-set tracking, index wrapping — all use bitmask operations (`|`, `&`, `~`, `& mask`, `Long.numberOfTrailingZeros`). Never use modulo (`%`), `contains()`, or linked-list iteration. See Plan Phase 6.13 Tier 1 for the filter mask (6.1 is an array, under P10).

## P5 — Lazy allocation for optional features

Counter memory, job handles, sub-sequence memory — null until first use. Null-check is cheaper than empty-array iteration. See Plan "Performance Principles" item 4.

## P6 — Final fields for JIT optimisation

Every construction-time field must be `final`. Enables constant folding, loop-invariant hoisting, and memory barrier elimination. See Plan Phase 6.11 for the full field audit and JIT effects.

## P7 — Common-case-first branching

The frequent outcome goes in the fall-through position. Early return for the common case. Rare paths in else/default. See Plan Phase 6.8 for the specific LogicGate.consume() restructuring.

## P8 — Hot methods stay small

Factor cold code (timers, error handling, diagnostics) into separate methods. A hot method is at most 325 bytecodes (`javap -c`), HotSpot's `FreqInlineSize`; above that it is not inlined however hot it is. See Plan Phase 6.15 for the DynamicFilter beta-path split.

## P9 — Shallow call chain, no shared megamorphic sites

Keep the per-signal call chain shallow and every hot method under 325 bytecodes. `MaxInlineLevel` is 15 on JDK 14 and later (9 before), so depth is not what binds first. What does: a call site that sees more than two receiver classes is not inlined at any depth, and HotSpot profiles a site by its bytecode position, not by the object that owns the field. A site executed by every gate, adapter or filter is shared by all of them. No method may exist only to call another. See Plan Phase 6.10 for the depth record and 6.9 and 6.20 for the shared sites.

## P10 — No collections, no linked lists

Flat arrays for data. Bitmask `long` for membership. `CircularArrayList` (power-of-2, `& mask`) for circular buffers. See Plan Phase 6.1 (adapter array), 6.13 Tier 1 (filter mask), and "Performance Principles" item 3. See Comparison "Hard Rules" item 2.

## P11 — Controller structural/modifier separation

One structural controller, and in a `CompositeController` exactly one modifier (`TimeoutController`). `next()` is structural-only. See Plan Phase 3.4 for the CompositeController design.

## P12 — Sequence completion: root vs sub-sequence

Root sequences call `match()` (fires rule). Sub-sequences pop and advance parent. The decision is made in one place, `Sequence.complete()`; controllers call it and never test the stack depth themselves. See Plan Phase 3.1.

## P13 — Capability completeness

Every original capability must be achievable. Implementation can differ when better. See Comparison Section 3.2 for removed capabilities, Section 4 for the traceability matrix, Plan phases 2-3 for restoration designs.

## P14 — Preserve superior PR designs

12 designs in the PR that are demonstrably better than the original. See Comparison Section 3.4 for the full analysis of each. Do not regress any of them. Where Section 3.4 records a limit of a design (items 2, 5, 6 and 12), the Plan section it names extends the design; that is not a regression.

## P15 — Code reads like hardware, not enterprise Java

Arrays, bitmasks, direct indexing, singleton processors, register files. Not interfaces-for-the-sake-of-interfaces, strategy-factory-observer chains, or layers of delegation. See Comparison "Hard Rules" items 3-5.

---

# Part 2: Review Gates

**Mandatory. Sequential. No exceptions.**

For each chunk: execute the gates in the chunk's `**Gates:**` field, in order. Each gate requires a concrete action — not "consider whether" but "do this and report the result." If a gate fails, fix the code and re-run ALL of the chunk's gates from the first, not just the failed one (earlier fixes may have introduced new issues).

For each phase: the last chunk of the phase is its "Phase N gate" chunk, which executes G8 through G11.

**You must report gate results explicitly.** For each gate, state: PASS (with evidence) or FAIL (with the specific violation found). "I believe this passes" is not a result. "Search found zero instances of `new ` in `LogicGate.consume()`" is a result.

## Per-Chunk Gates

### G1 — Compilation and tests

1. Run the sequencing suite (the command is in the Breakdown, "Commands") and report the totals: every test class in `drools-test-coverage/test-compiler-integration/src/test/java/org/drools/mvel/integrationtests/phreak/sequencing/`, plus `PatternDSLSequence*Test` and `SequencingReview*Test` in `drools-model/drools-model-compiler`. The suite command builds what it tests.
2. A separate build (`make dev`, the repository's partial build, which requires `jbang`; or the Maven command in the Breakdown) is needed only if the suite is not run.
3. `git diff HEAD --stat` shows no deleted test file, and the added lines contain no `@Ignore` or `@Disabled`. The one exception is a chunk whose instructions say to remove a `@Disabled` from a review reproducer test.

A reproducer test that the chunk is meant to fix must pass. A reproducer test for a later chunk stays `@Disabled` and is not counted.

### G2 — Hot-path allocation audit

**How to execute:** For each method you wrote or modified that is on the hot-method list in Plan 6.15, and each method it calls that is not on that list:
1. Zero `new` outside a `throw`. One exception: `SequenceMemory.record`, called from `SignalAdapter.receive` on a recording sequence, allocates and doubles the history array (Plan 3.7); step 6 covers it after warm-up.
2. Zero `->` or `::` in a method body. Method references and lambdas stored in `final` fields at build time are outside method bodies on the hot path and are allowed.
3. Zero enhanced `for` over anything but an array.
4. Zero calls that pass a primitive to a parameter of type `Object` or of a type variable (`Map.get(intKey)` boxes the int; `LongPredicate.test(longValue)` does not).
5. Once chunk 1.2 is committed: no `createContext()` call is reachable from `DynamicFilter.assertObject()`. Until chunk 1.2 is committed this step is not run.
6. The zero-allocation test (Breakdown chunk 0.2) passes.

**Result:** Zero allocations. Not "minimal" — zero. Reference: Plan Phase 5.1 for the full hot path, Plan Phase 6.14 for the zero-allocation test.

A store to a primitive field is not an allocation and is not counted here. The delivery path makes such stores (Plan 1.6): on the node memory at the beginning and end of each delivery, and none per adapter. `DynamicFilter.assertObject` assigns no field of an adapter, in the third fix commit and in every chunk after it; chunks 1.6, 6.1 and 6.15 each carry a Verify line for it.

### G3 — Virtual dispatch audit

In each modified hot-path method, count the call sites that invoke an interface method or a non-final method of a non-final class, before and after the change. After must be at most before, unless the chunk states the expected count. `SequenceNodeMemory` is not declared final, so the calls `AlphaAdapter.assertObject` makes on it around each delivery (`getDeliveryEpoch`, `getDeliveryMark`, `beginDelivery`, `endDelivery`; Plan 1.6) are counted by this rule, although the class has no subclass and each is made once per event; chunk 1.6 states the expected count with them. Reference: Plan Phase 5.2 for the dispatch count, Phases 6.9 and 6.20 for the call site analysis.

### G4 — Dimension checks

Perform each "Code review: ... (Dim N)" check in the chunk's Verify list and report its result. A chunk with no such line has no G4. Reference: Plan "Review Dimensions" section for what each dimension asks.

### G5 — Capability equivalence check

**How to execute:** For every capability your change restores:
1. Port the original's test class for the capability (named in the chunk) to the PR API and run it. The original is repository `https://github.com/mdproctor/drools`, commit `5fd8820e67c` (on branch `sequentiallogic`; the branch has later commits that were not reviewed, so use the commit). Read a file from it with `git show 5fd8820e67c:<path>`.
2. List every assertion that had to change, and for each the Plan sentence that authorises the change.
3. If your implementation removes something the original had (a method, a code path, a field): STOP, unless the Plan section says to remove it.

G5 step 1 does not apply where the Plan says the original's behaviour is not the reference: `DelayFromActivatedTimer` (unfinished in the original); `nor` and `nand` (incorrect in the original); the step failure handler (restored, but reached from all four failure sites, installable, and told the cause, as a `Sequence.FailureCause`, and the source of the failure, the gate or counter that failed, where the original reached it from one site, could not install one and had neither; Plan 3.8, 3.9); and `CompositeController` (one primary and exactly one `TimeoutController` modifier, of which only `arm()` is called; no original class is ported, Plan 3.4). Four behaviours are defined by the Plan although their ported class remains the reference for the rest, and are not removals under step 3: when the job of a `DelayFromMatchTimer` fires on a gate that is not matched, nothing happens, the step waits and a later match starts a new delay, where the original's code called a fail method that was empty (Plan 2.2); a veto restart sets the count to 0, clears the sequence's own output slot and calls `onStart` again, and the count is also reset when a sequence is activated, which the original never did (Plan 3.3, 3.5, 3.7); a counter that stops matching fails the sequence with `FailureCause.COUNTER`, and counters reset on deactivation (Plan 2.1); and the DSL shows a loop predicate the 1-based pass number, `SequenceContext.getPass()`, while the engine's `getCount()` and the ported loop tests keep the original's values (Plan 3.3, 4.6). For all of these, the Plan section defines the behaviour and the chunk names the test.

Reference: Comparison Section 3.2 (what was removed), Section 4 (traceability).

### G6 — Design intent check

**How to execute:**
1. Open the Plan section referenced by this chunk's `**Plan:**` field.
2. List each signature, field type and call order in the Plan's code sketch as *same* or *different* in your implementation.
3. Each *different* cites the Plan sentence that allows it. If there is none, align with the Plan.
4. Search the diff for `@param`, `@return`, `Optional<`, and new `interface`, `enum` and builder class declarations. Each hit cites the Plan section that asks for it; otherwise remove it.
5. Search the diff's added lines for comments. A comment that says what the code does is removed; a comment that says why stays (Hard Rule 3). Diagrams, tables and counts go in `docs/`, with a one-line pointer in the code. Comments in a Plan sketch are annotation for the reader and are not copied into source.

Reference: Breakdown `**Plan:**` field, Comparison "Hard Rules" items 3-5.

### G7 — Regression check

1. Run `GatesTest`, `VetoSignalProcessorTest`, `PhreakSequencerNotStepTest`, `PhreakSequencerAbsentOneOfNoneOrAllStepTest`, `PhreakSequencerTimeoutTest`, `SequenceCloneTest`, `CircularArrayListTest` and `PatternDSLSequence*Test`. The listed classes are part of the G1 suite; cite their lines from the G1 output. No second run.
2. Search the diff's removed lines for `deliveryEpoch`, `deliveryMark`, `deliveryCount`, `registrationStamp`, `beginDelivery`, `endDelivery`, `thisStepIndex`, `statusCanRevert`, `clearInputBit`, `notifyRuleLinkSegment`, `& mask` and `setStreamMode`. Each hit is matched by an added line or by the chunk's instructions.

Reference: Comparison Section 3.4 (12 PR designs to keep) and Section 3.3 (genuine improvements).

## Per-Phase Gates (additional)

### G8 — Integration verification

Each capability restored in the phase has a test that drives it through `session.insert`; name it. Run the G1 suite. Reference: Plan "Test Strategy" section for test locations and patterns.

### G9 — Cross-reference verification

List the commit of every chunk in the phase. For each row of the Comparison traceability matrix (Section 4) that names a Plan section implemented by a chunk of this phase, name the chunk and the test that cover it. The phase's gate chunk in the Breakdown lists those rows; a phase is a phase of the Breakdown, which does not always group sections as the Plan numbers them. A row whose Plan column is "—" or "deferred" names no section and is not reported.

### G10 — Performance verification

Run the benchmarks of Breakdown chunk 0.1 and the zero-allocation test of chunk 0.2. Report each number against the baseline recorded by chunk 0.1. A benchmark fails when it is worse than its baseline by more than the two error terms added together: higher for a time per operation (ns/op, the review micro-benchmarks), lower for a throughput (ops/s, the end-to-end benchmarks). Any failing benchmark, or any allocated byte in the zero-allocation case, fails the phase. A benchmark or variant that a chunk deleted is not run and not reported.

### G11 — Second-pass design review

1. List the methods in the phase's diff whose body is one call that passes the method's own parameters unchanged. Each must implement an interface or abstract method. The phase's diff is `git diff <commit before the phase's first chunk> HEAD`; for a chunk that lists G11 itself it is the chunk's own diff (`git diff HEAD`); for the final gate it is everything since the commit before chunk 0.3.
2. Once chunk 6.11 is committed, and in chunk 6.11 itself: every instance field of the classes in the Plan 6.11 tables is `final`, or is on that section's list of fields that cannot be final, or, until chunk 7.9 is committed, is in its "Final from 7.9" table. Until then this step is not run; chunk 6.11 is what makes the fields final.
3. `javap -c` size of each hot-path method (Plan 6.15 list) that exists is at most 325 bytes.

Reference: P6, P8, P9, P15.
