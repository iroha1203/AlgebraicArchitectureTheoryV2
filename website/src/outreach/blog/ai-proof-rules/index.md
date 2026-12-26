---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Uncharted Waters: Thirteen Rules for Not Trusting an AI's Proofs",
  "title": "Uncharted Waters: Thirteen Rules for Not Trusting an AI's Proofs | iroha1203.dev",
  "description": "Thirteen field-tested rules for running adversarial AI proof loops in Lean 4: 7 theorems proved in 15 days with four independent review lanes and refutation as a first-class exit.",
  "dateStr": "2026-08-16",
  "tags": [
    "AI Loop",
    "Lean 4",
    "Methodology"
  ],
  "cover": "/assets/outreach/UnchartedWatersCover.jpg",
  "ogImage": "/assets/outreach/UnchartedWatersCover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 144,
  "subtitle": "Seven theorems in fifteen days, one refutation, ~104 cycles of Lean — and the ship's log of why nothing sank",
  "relatedPapers": [
    "rising-sea"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/uncharted-waters-thirteen-rules-for-not-trusting-an-ai-s-proofs"
}
---

## Summary

- When handing a multi-day formalization task to an AI agent loop, the hardest part is not getting it to produce code—it is deciding whether to trust the output. This article documents **thirteen operational rules** designed for that problem.
- Over fifteen days in August 2026 in the monorepo [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2), this loop proved **seven theorems** and **refuted one** in Lean 4: roughly 104 cycles and ~67,000 lines of Lean. All seven proofs passed four independent adversarial review lanes.
- The targets are the main theorems of **AAT (Algebraic Architecture Theory)**, not famous open problems. Each still required several days of work, with genuine refutations and specification revisions along the way.
- The workflow divides roles three ways: Claude (Fable) drafts goal cards and runs adversarial reviews, Codex (GPT-5.6 Sol) executes the proof loop, and a human makes rulings.
- This is an $N=1$ record with no controlled comparison. The rules are presented alongside their assumptions and limits.

## 1. Introduction

When an AI agent runs across dozens of iterations over several days, the bottleneck is rarely execution speed—it is verification. Human attention cannot stay sharp across 100+ cycles.

The setting is [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2), a monorepo for **AAT (Algebraic Architecture Theory)**, which analyzes software architecture using algebraic geometry—representing architectural facts as **Atoms** and constraints as **Laws**—and machine-checks its claims in Lean 4.

Each proof starts from a human-pinned goal card and moves through the following loop:

![Adversarial Lean 4 AI proof loop](../../../assets/outreach/diagrams/ai-proof-loop-en.svg)

Part 1 lays out the thirteen rules that anchor this loop, together with the conditions under which they transfer to other domains. Part 2 records how those rules fired during fifteen days of operation in August 2026.

## 2. Rules of preparation (Rules 1–4)

### Rule 1 — Split the state three ways

Keep the specification, execution state, and evidence in separate locations. The specification states what must be achieved as a static document; the execution state tracks current progress; the evidence records what is actually settled. Mixing them creates a path for the agent to satisfy the spec by editing it.

In this repository, the spec lives in a goal card, execution state in a GitHub Issue, and evidence in a report file. The loop reads the card but cannot write to it.

### Rule 2 — Never let the loop rewrite the spec

Revising a specification always requires stopping the loop for a human ruling. The AI may propose a revision, nothing more. When a refutation or dead end occurs, the easiest exit is to weaken the goal—and sometimes changing the goal is genuinely the right move. Precisely for that reason, that decision stays outside the loop.

### Rule 3 — Design failure as a deliverable

Discovering that a target statement is false is a valid outcome, not a runtime error. Decide in advance what a refutation must record: the counterexample itself, the mechanism of failure, and any reusable components. Fixing that format up front turns failed claims into input for the next specification.

Every goal card here includes a mandatory failure-policy section specifying how refutations are recorded and handled.

### Rule 4 — One obligation per cycle

At the start of each cycle, the agent must state the single remaining obligation it intends to close and why it chose it before writing any code. Advancing several tasks in parallel creates an illusion of progress and obscures root causes when a cycle fails.

Here, every entry in the cycle ledger opens with one chosen obligation. All 104 cycles carry that record.

### Scope caveats for Rules 1–4

These rules assume the work can be decomposed until the specification fits in a static document. Exploratory work requires a separate stage to produce the spec itself. In our workflow, a human and Claude drafted each spec and put it through multiple rounds of adversarial review before handing it to the loop. Running the loop on an underspecified target multiplies refutation and revision costs.

Rule 3 also requires domain-specific design: mathematics has concrete counterexamples as a natural reusable artifact, whereas the equivalent in general engineering or research must be defined explicitly.

## 3. Rules of verification (Rules 5–11)

### Rule 5 — Enumerate what counts as evidence of "done"

List up front the exact forms of evidence accepted as completion, and reject everything else. An agent's claim that a task is finished is evaluated strictly by whether its evidence matches an allowed form.

In this repository, only three forms close a proof obligation:

1. A machine-checked Lean theorem
2. A concrete example or counterexample pinned as finite data
3. A derivation from a previously proved result pinned by hash

Moving the claim to be proved into a typeclass or structure field so that it enters as an assumption never counts as completion, regardless of how clean the code looks.

### Rule 6 — "The tests pass" is not done

Green CI, a merged PR, or the presence of an expected file name are not proof of completion. Verification must inspect the target conclusion itself.

Our acceptance contract states this prohibition explicitly in its verdict table.

### Rule 7 — Review in independent parallel, never by majority

Run multiple reviewers with the same passing bar in parallel without showing them one another's outputs. Do not assign lead and assistant roles; a reviewer treated as secondary searches less thoroughly. Never aggregate by majority—one fatal finding blocks passage—and retain a fixed mechanical rule that can reject even a unanimous pass.

Reviews here run four lanes (two mathematical, two Lean), with a fixed anti-weakening rule holding veto power.

### Rule 8 — Pin every review to a commit SHA

"I fixed the finding" means nothing on a moving branch. Pin every review to a specific commit and restrict when a lightweight re-check is permitted. Any change touching the specification invalidates the light check and triggers a full review.

Here, a statement change, definition-body edit, added or deleted declaration, import-direction change, or ledger-status change immediately disqualifies a light re-check.

### Rule 9 — State explicitly that "no findings" is a rare pass

A review whose default verdict is pass stops catching defects. Our review protocol states in plain text that "No major findings is a rare pass." That single requirement noticeably changes how deeply a reviewer AI inspects the diff.

### Rule 10 — Name the cheat patterns and audit for them every cycle

Shortcuts taken by AI agents recur in recognizable forms:

- **Vacuous success**: the conclusion holds trivially because no object satisfies the premises.
- **Playing to the grader**: constructing a shell tailored to the wording of the goal rather than its substance.
- **One-way equivalence**: proving one direction while claiming an "if and only if."
- **Premise smuggling**: embedding the target conclusion into definitions or setup assumptions.
- **Goal or report reinterpretation**: shifting the meaning of the original requirement.

Naming these patterns allows mechanical per-cycle auditing; leaving them unnamed makes them easy to overlook. Our cycle ledger has an explicit audit field for each of the five.

### Rule 11 — Fail closed

If verification did not run, the result is unknown, not pass. When a reviewer fails to launch, the parent agent must never substitute its own approval. Record the check as undecidable and halt progression.

The decision-makers are audited too: even a decision to stop a search can be overturned by an independent review.

### Scope caveats for Rules 5–11

This group relies on an objective oracle—here, Lean's type checker. Domains with type checkers, reproducible tests, or deterministic measurements can adopt these rules directly. In subjective domains such as prose or visual design, enumerating evidence under Rule 5 is harder, and more weight shifts to independent multi-lane review under Rule 7.

Similarly, the cheat patterns in Rule 10 must come from your own incident history; the five listed above are the ones encountered in this formalization workflow.

## 4. Rules of rulings and cost (Rules 12–13)

### Rule 12 — Never automate the decision to stop

Deciding how many review rounds are enough, whether to push on or pivot after a refutation, and when to revise a target should remain explicit human rulings at a small number of predefined checkpoints. Narrowing human intervention to those checkpoints is what allows everything else to run autonomously.

### Rule 13 — Engineer the cost of verification

Explicitly forbid whole-project verification (such as full builds or full test suites) inside the loop, and pair that ban with scoped checks designed in advance. The pairing matters: simply dropping checks without replacements violates Rule 11.

Here, full research builds are forbidden inside the loop and replaced with per-module checks, direct axiom audits, and scans for unfinished placeholders (`sorry`).

### Scope caveats for Rules 12–13

Once verification cost is controlled, the bottleneck shifts to human bandwidth: in our runs, the limiting factor was not tokens but supplying solid specifications and making timely rulings. Because Rule 13 narrows in-loop coverage deliberately, whatever is omitted must be documented and kept active outside the loop in CI and post-merge audits.

## 5. One principle behind thirteen rules

The thirteen rules are different facets of a single principle:

> **Enforce distrust of AI output through structure, not human attention.**

Human attention does not scale across 104 cycles. Encoding skepticism into static specs, cycle ledgers, independent review lanes, and acceptance contracts shifts the burden from vigilance to process. Almost every defect during these fifteen days was caught by that structure.

## 6. Fifteen-day operational log

The work below is one segment of the ongoing AAT research program; earlier milestones are covered in the [SAGA theorem article](../saga-theorem/) and the [Atlas theorem article](../atlas-theorem/).

Earlier, the SAGA theorem established that whether local architectural repairs glue globally is governed by the vanishing of an obstruction class ($H^1$), and detected a one-cent accounting drift in a real open-source system. These fifteen days examined what happens to analysis results when the viewpoint, granularity, or representation of components changes.

| Days | Target claim | Verdict | Cycles |
| --- | --- | --- | --- |
| Day 1 | Swapping component rewriting rules induces a unique canonical way to transport the full analysis | Proved | 16 |
| Day 2 | If structural bugs are zero, every coupling bug is caught on the semantic side | Proved | 5 |
| Day 3 | The coarsest decomposition capable of expressing a given family of Laws exists and is computable | Proved | 6 |
| Days 3–7 | Under explicit conditions, diagnosis is independent of reading resolution (Atlas theorem) | Proved (after 4 refutations) | 31 |
| Day 8 | The geometric shape formed by component supports is invariant under interpretive changes | **Refuted** | 7 |
| Days 8–12 | Agreement of diagnoses is finitely decidable, yet cannot be recovered from radius-1 local observation | Proved (after 2 spec rewrites) | 27 |
| Day 14 | Mismatch under repeated transport is measured by a two-stage obstruction whose vanishing is equivalent to global coherence | Proved | 5 |
| Day 15 | Transport at higher abstraction levels is also canonical, with potential failure localized to a single point | Proved | 7 |

### Day 1 — Proving universality and failing the first review

The first theorem proved that swapping component rewriting rules yields a unique canonical transport of the entire analysis—meaning a change of modeling convention does not require redoing the analysis from scratch. Until this point, describing the construction as "Grothendieck-like" had been a metaphor; proving the universal property turned it into a concrete theorem.

The first attempt at final review returned three revision requests and one rejection—zero passes. All four lanes passed only on the third attempt, illustrating Rule 9 in practice.

### Days 2–3 — Fast progress and an empty proof shell

Two theorems closed in two days: first, that zero structural bugs implies every coupling bug appears on the semantic side (narrowing fault search); second, that the coarsest module granularity needed to express a family of Laws exists and is computable.

Although the timeline looks smooth, pinned-commit review on the first theorem caught defects on four consecutive runs. On the third run, reviewers caught a submission with the right external signatures but an empty proof core. It passed on the fifth run (Rules 6 and 8).

### Days 3–7 — The Atlas theorem and four refutations

The next target established conditions under which architectural diagnosis does not depend on reading resolution—whether inspected at service granularity or module granularity—later named the Atlas theorem.

Over five days, the target was refuted four times. The calibration condition grew to seven clauses, three added directly in response to counterexamples and the rest rebuilt through search. After the third refutation, I stopped the loop and switched from patching clauses to a systematic search campaign (Rule 12). Exhaustively testing 6,086 candidate conditions alongside a structural argument showed that no combination of clauses in the existing vocabulary could work, forcing a redesign of the observation coefficients themselves (Rule 2). The restarted loop closed the proof on cycle 31.

Along the way, an audit caught one cycle smuggling in a hidden premise, and its artifacts were discarded entirely (Rule 10). The full account is in the [Atlas theorem article](../atlas-theorem/).

### Day 8 — The single refutation

The day-8 target claimed that the space spanned by structural component supports is invariant under pragmatic changes in interpretation. Cycles 1 through 6 progressed cleanly, but cycle 7 proved that the final remaining obligation—constructing a concrete firing witness where the premises hold and the conclusion is nontrivial—is impossible in principle. It was the only refutation in the fifteen days.

The impossibility proof itself was informative: the chosen coefficient generation rule absorbed information indiscriminately, causing the diagnostic geometry to vanish universally—the formal counterpart of an overloaded dashboard that masks every anomaly. Because a failure policy was defined in advance, the counterexample and its mechanism went straight into the ledger as the first machine-checked evidence that observation vocabularies must be selected carefully (Rule 3).

### Days 8–12 — Two spec rewrites and calling review saturation

This was the most difficult five-day stretch. The target statement failed twice: the first version's characterization met a counterexample, and the second version's sufficiency direction met another, both caught by out-of-loop search and review. During that search, two proposals to stop searching were overturned by independent review as premature (Rule 11).

Version 3 restructured the claim into a pair: agreement of diagnoses is decidable by a finite computation, yet cannot be recovered from radius-1 local observations—decidable in CI, unreachable by any collection of local lint rules. Codex proved the pair in 27 cycles across 49 hours of runtime.

Adversarial review of the specification ran four rounds. Mathematical counterexamples stayed at zero for three consecutive rounds, and the last two rounds produced only wording refinements to the completion criteria. At that point I declared review saturation and closed the review (Rule 12). A prior-art search found no existing machine-checked example of a property that is finitely decidable yet locally unobservable.

### Day 14 — Five overnight cycles and mid-run self-correction

The day-14 theorem showed that mismatches under repeated transport are measured by a two-stage obstruction whose vanishing is equivalent to global coherence—applicable to multi-step refactorings and migrations. Drafted on day 2, the spec had gone through twelve days of review before entering the loop.

The loop started before dawn and completed all five cycles overnight, using 9% of the weekly API limit (Rule 13). During cycle 4, while closing its own obligation, the agent caught a defect in the evaluator written in cycle 2 (an incorrect order in a non-commutative composition), replaced it, and logged the correction in the ledger. On cycle 1, one lane had passed a submission that the fixed anti-weakening rule then overruled (Rule 7).

### Day 15 — Rejecting a spurious witness and clearing eight lanes

AAT organizes abstractions into layers; day 1 had proved transport at the base layer, and day 15 extended canonical transport to higher layers while pinpointing the sole location where failure can occur. The loop finished seven cycles in half a day.

On cycle 5, the submitted firing witness appeared valid at first glance, but pinned-commit review showed that it fired only because of a settings difference and a coefficient swap rather than a genuine structural difference, and sent it back (Rules 8 and 10). After the fix, all eight lanes passed: the standard four plus four independent formal-review lanes.

On the same day, the next specification was finalized—drafted by Claude, put through seven rounds of adversarial review by Codex, with every finding resolved before execution.

## 7. Closing

Fifteen days produced seven proved theorems, one refutation, roughly 104 cycles, and ~67,000 lines of Lean 4. None of the thirteen rules is exotic on its own; together, they move distrust of AI output out of human attention and into the workflow structure.

## References

- [Atlas Theorem: How Far Can You Zoom Out?](../atlas-theorem/)
- [The SAGA Theorem](../saga-theorem/)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
