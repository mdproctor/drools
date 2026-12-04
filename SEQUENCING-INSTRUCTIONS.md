# Sequencing Engine: Implementation and Review Instructions

**Read order:** `SEQUENCING-COMPARISON.md` → `SEQUENCING-RESTORATION-PLAN.md` → this document → `SEQUENCING-WORK-BREAKDOWN.md`

This document defines the principles and verification gates. The other documents contain the detailed analysis and designs. Each principle and gate here has a code (P1, G1, etc.) that the other documents reference.

---

## Enforcement Model

This section governs how you apply the principles and gates below. Read it before anything else.

**Every principle (P1-P15) is a hard constraint, not a suggestion.** When implementing a chunk, you must verify your code against every principle listed in that chunk's `**Instructions:**` field. "Verify" means: re-read the principle, re-read your code, and confirm there is no violation. If you find a violation, fix it before proceeding. Do not rationalise violations ("it's only one allocation", "this branch order doesn't matter for small inputs", "this extra method level is fine"). The principles exist because these "small" deviations compound into measurable throughput loss.

**Every gate (G1-G11) is a mandatory checkpoint, not a recommendation.** When completing a chunk, you must pass through every gate listed in that chunk's `**Gates:**` field, in order, one at a time. Each gate requires a concrete action (compile, grep, count, read, diff — not "think about"). If a gate fails, stop and fix before moving to the next gate. Do not defer gate failures to "fix later." Do not combine gates or skip gates that "obviously pass." Execute each one.

**The correct mental model is a hardware verification pipeline.** Each principle is a design rule check (DRC). Each gate is a test point. A chip that fails one DRC does not tape out. Code that fails one gate does not commit.

**Common LLM failure modes this model prevents:**

| Failure Mode | What Happens | Prevention |
|-------------|-------------|------------|
| "I'll handle it holistically" | Principles are acknowledged in aggregate but not checked individually | Each principle has a code (P1-P15). The chunk lists specific codes. Check each one. |
| "This is obviously fine" | A gate is skipped because the change "looks simple" | Gates are mandatory regardless of change size. A one-line change still passes through G1-G7. |
| "I'll verify at the end" | Verification is deferred to phase completion | Per-chunk gates (G1-G7) run on EVERY commit, not at phase end. Phase gates (G8-G11) run additionally at phase boundaries. |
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

Set membership, active-set tracking, index wrapping — all use bitmask operations (`|`, `&`, `~`, `& mask`, `Long.numberOfTrailingZeros`). Never use modulo (`%`), `contains()`, or linked-list iteration. See Plan Phases 6.1, 6.13 for the adapter and filter dispatch designs.

## P5 — Lazy allocation for optional features

Counter memory, job handles, sub-sequence memory — null until first use. Null-check is cheaper than empty-array iteration. See Plan "Performance Principles" item 4.

## P6 — Final fields for JIT optimisation

Every construction-time field must be `final`. Enables constant folding, loop-invariant hoisting, and memory barrier elimination. See Plan Phase 6.11 for the full field audit and JIT effects.

## P7 — Common-case-first branching

The frequent outcome goes in the fall-through position. Early return for the common case. Rare paths in else/default. See Plan Phase 6.8 for the specific LogicGate.consume() restructuring.

## P8 — Hot methods stay small

Factor cold code (timers, error handling, diagnostics) into separate methods. Hot methods should compile to <500 bytes of machine code. See Plan Phase 6.15 for the DynamicFilter beta-path split.

## P9 — Inlining depth ≤ 9

HotSpot's default `MaxInlineLevel`. The signal path is currently 8-9 levels. No method redirect that serves only to call another method. See Plan Phase 6.10 for the depth count.

## P10 — No collections, no linked lists

Flat arrays for data. Bitmask `long` for membership. `CircularArrayList` (power-of-2, `& mask`) for circular buffers. See Plan Phase 6.1, 6.13, and "Performance Principles" item 3. See Comparison "Hard Rules" item 2.

## P11 — Controller structural/modifier separation

One structural controller (owns step advancement) + zero or more modifier controllers (add behaviour around advancement). `next()` is structural-only. See Plan Phase 3.4 for the CompositeController design.

## P12 — Sequence completion: root vs sub-sequence

Root sequences call `match()` (fires rule). Sub-sequences pop and advance parent. Always check `stackDepth`. See Plan Phase 3.3 (LoopController).

## P13 — Capability completeness

Every original capability must be achievable. Implementation can differ when better. See Comparison Section 3.2 for removed capabilities, Section 4 for the traceability matrix, Plan phases 2-3 for restoration designs.

## P14 — Preserve superior PR designs

12 designs in the PR that are demonstrably better than the original. See Comparison Section 3.4 for the full analysis of each. Do not regress any of them.

## P15 — Code reads like hardware, not enterprise Java

Arrays, bitmasks, direct indexing, singleton processors, register files. Not interfaces-for-the-sake-of-interfaces, strategy-factory-observer chains, or layers of delegation. See Comparison "Hard Rules" items 3-5.

---

# Part 2: Review Gates

**Mandatory. Sequential. No exceptions.**

For each chunk: execute gates G1 through G7 in order. Each gate requires a concrete action — not "consider whether" but "do this and report the result." If a gate fails, fix the code and re-run ALL gates from G1, not just the failed one (earlier fixes may have introduced new issues).

For each phase: after all chunks are committed, execute G8 through G11 as a final phase-level verification.

**You must report gate results explicitly.** For each gate, state: PASS (with evidence) or FAIL (with the specific violation found). "I believe this passes" is not a result. "Grep found zero instances of `new ` in `LogicGate.consume()`" is a result.

## Per-Chunk Gates

### G1 — Compilation and tests

All existing tests pass. No test deleted or `@Ignored`. Compile succeeds. Reference: Breakdown "Verify" section for each chunk lists the specific compile scope and test suite.

### G2 — Hot-path allocation audit

**How to execute:** For every method you wrote or modified that is on the hot path:
1. Read the method line by line. For each line, ask: "Does this cause a heap allocation?"
2. Grep the method for `new ` (with trailing space). Every hit must be in an exception constructor or justified.
3. Grep for `->` and `::` (lambda/method-reference syntax). Method references stored in `final` fields at construction time are OK. Any other occurrence is a violation.
4. Check every method call: does the target method accept a generic type parameter where you're passing a primitive? (`Map.get(intKey)` boxes the int. `LongPredicate.test(longValue)` does not.)
5. Check for enhanced `for` on a Collection type (creates Iterator). Enhanced `for` on an array is OK.

**Result:** Zero allocations. Not "minimal" — zero. Reference: Plan Phase 5.1 for the full hot path, Plan Phase 6.14 for the zero-allocation validation test.

### G3 — Virtual dispatch audit

Count virtual dispatches through your change. Compare against pre-change. If you added one, justify it. Reference: Plan Phase 5.2 for the dispatch count, Phase 6.9 for the call site analysis.

### G4 — 17-dimension verification

For each of the 17 review dimensions, ask the dimension's question about your change. Reference: Plan "Review Dimensions" section — the table has the specific question for each dimension.

### G5 — Capability equivalence check

**How to execute:** For every capability your change touches:
1. Open the ORIGINAL implementation (branch `origin/sequentiallogic` in the original repo at `/Users/mdproctor/dev/droolsoct2025`). Read the original code for this capability.
2. Open your implementation. Read it.
3. Compare: does your implementation handle the same inputs, produce the same outputs, and cover the same edge cases?
4. If your implementation differs: write one sentence explaining why it's better (performance, correctness, simplicity). If you can't write that sentence, your implementation is wrong.
5. If your implementation removes something the original had (a method, a code path, a field): STOP. This is not acceptable unless the Plan explicitly says so (e.g., replacing `SignalStatus[]` with `matchedMask`). Check Plan Phase for the item — if it says "remove," proceed. If it doesn't, you've introduced a regression.

Reference: Comparison Section 3.2 (what was removed), Section 4 (traceability).

### G6 — Design intent check

**How to execute:**
1. Open the Plan section referenced by this chunk's `**Plan:**` field.
2. Read the Plan section's code sketch (if any). Compare your implementation against it line by line.
3. Check: same data structures? Same field types? Same method signatures? Same control flow?
4. If your implementation deviates from the Plan's code sketch: is the deviation an improvement that satisfies the same principles (check the `**Instructions:**` codes on the plan phase)? If yes, document the deviation. If no, align with the Plan.
5. Check for AI-typical patterns you may have introduced without realising:
   - Multi-line Javadoc with `@param`/`@return` on obvious methods → remove
   - Comments explaining WHAT the code does → remove (only WHY is acceptable)
   - `Optional<T>` where null works → revert
   - Builder pattern where a simple constructor works → revert
   - Extra interface where there's only one implementation → remove
   - Enum where a boolean or int works → revert

Reference: Breakdown `**Plan:**` field, Comparison "Hard Rules" items 3-5.

### G7 — Regression check

`git diff` your changes. Read every deleted line. Check Comparison Section 3.4 (12 superior PR designs) and Section 3.3 (14 genuine improvements) — did you accidentally revert any?

## Per-Phase Gates (additional)

### G8 — Integration verification

Run the ENTIRE sequencing test suite. Write end-to-end tests for restored capabilities (not just unit tests). Reference: Plan "Test Strategy" section for test locations and patterns.

### G9 — Cross-reference verification

Check the Comparison traceability matrix (Section 4). Is this phase's finding marked "Covered"? Are ALL breakdown chunks for this phase done? Reference: Comparison Section 4, Breakdown phase sections.

### G10 — Performance verification

Run benchmarks (Plan Phase 5.5) if they exist. Run zero-allocation test (Plan Phase 6.14) if it exists. Any regression blocks the phase.

### G11 — Second-pass design review

Read your code one more time as if you've never seen it. Ask: Does it read like a hardware register file (correct) or an enterprise service layer (wrong)? Is there any method that just redirects? Any field that could be `final`? Any hot method with cold code that should be factored out? Reference: P6, P8, P9, P15.
