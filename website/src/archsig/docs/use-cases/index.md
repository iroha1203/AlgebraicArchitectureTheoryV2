---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Use Cases — ArchSig v0.6.0"
heading: "Practical Use Cases (All 12 Scenarios)"
eyebrow: "DOCS // USE CASES"
description: "Twelve end-to-end engineering playbooks for ArchSig v0.6.0: design search, test design & optimization, spec checks, repair optimization, edit impact, PR merging, staged rollouts, and TLA+."
order: 213
llmsLabel: "ArchSig Docs: Practical Use Cases (EN)"
---

> **What you will learn**: This page walks through 12 concrete engineering scenarios spanning design search, test design, verification, repair, spec changes, concurrent PR merges, staged rollouts, and TLA+ model checking—selecting and reusing from one shared set of Laws.

Pick a scenario from the table below to jump straight to the workflow you need. For choosing an AI agent SKILL, see [Bundled SKILLs](../../skills/); for looking up diagnostic codes, see [Troubleshooting](../troubleshooting/).

## Quick Scenario Lookup

| # | Engineering Problem / Goal | Scenario | Primary Commands | Recommended SKILL |
| ---: | --- | --- | --- | --- |
| 1 | Check whether observed code facts follow specs, business rules, or conventions | [Scenario 1](#scenario-1-verify-code-against-specs-and-business-rules) | `record`, `verify` | `archsig-spec-check` |
| 2 | Enforce layered architecture, ownership, dependency edges, and fanout caps | [Scenario 2](#scenario-2-enforce-layered-architecture-dependencies-and-fanout-caps) | `verify`, `solve` | `archsig-spec-check` / `archsig-design-explore` |
| 3 | Find safe repair candidates and minimize edit scope and cost | [Scenario 3](#scenario-3-find-safe-repair-candidates-and-minimize-edit-scope-and-cost) | `solve`, `solve --optimize`, `explain`, `verify --on` | `archsig-design-explore` |
| 4 | Diagnose why a proposed edit fails and compare designs for future requirements | [Scenario 4](#scenario-4-diagnose-rejected-edits-and-compare-designs-for-future-requirements) | `solve --why-not`, `solve --diagnose`, `solve --future-req` | `archsig-design-explore` |
| 5 | Pinpoint impacted rules after code edits and verify internal refactoring | [Scenario 5](#scenario-5-pinpoint-impact-after-code-edits-and-verify-internal-refactoring) | `status`, `lock`, `diff`, `compose --internal-replace` | `archsig-diff-check` |
| 6 | Prioritize conflicts across static analysis, LLM readings, and specs | [Scenario 6](#scenario-6-prioritize-conflicts-across-static-analysis-llm-readings-and-specs) | `record --candidate`, `triage`, `diff` | `archsig-spec-check` |
| 7 | Verify incrementally without reading everything; check repeated ops or local fixability | [Scenario 7](#scenario-7-verify-incrementally-and-check-repeated-operations-or-local-fixability) | `verify`, `plan-obs` | `archsig-spec-check` / `archsig-observe` |
| 8 | Disambiguate legacy code with minimal effort and catch integer-only pitfalls | [Scenario 8](#scenario-8-disambiguate-legacy-code-with-minimal-effort-and-catch-integer-pitfalls) | `plan-obs`, `solve` | `archsig-observe` |
| 9 | Enforce consistency and ID equivalence across polyglot microservices | [Scenario 9](#scenario-9-enforce-consistency-and-id-equivalence-across-polyglot-services) | `verify`, `triage --aliases` | `archsig-observe` |
| 10 | Merge concurrent PRs/team models and plan safe staged rollouts | [Scenario 10](#scenario-10-merge-team-models-and-concurrent-prs-and-plan-staged-rollouts) | `compose` (`--assemble` / `--merge` / `--visibility` / `--migrate`) | `archsig-design-explore` / `archsig-observe` |
| 11 | Model-check concurrent deadlocks and guarded transitions with TLA+ (TLC) | [Scenario 11](#scenario-11-model-check-concurrency-and-deadlocks-with-tla-tlc) | `tla export`, `tla ingest`, `verify` | `archsig-observe` |
| 12 | Design fault-separating test inputs and safely reduce or merge redundant CI tests | [Scenario 12](#scenario-12-design-fault-separating-tests-and-safely-reduce-or-merge-ci-tests) | `diff --impact`, `plan-obs --check-fibers`, `solve` | `archsig-diff-check` / `archsig-observe` |

---

## Scenario 1: Verify Code Against Specs and Business Rules

- **When to use**: You want to verify that facts observed from real code obey business rules (discount caps, API auth preconditions, invoice totals) without false alarms when a `when` precondition does not apply.
- **How it works**:
  1. Record facts observed from code (by a static analyzer, AI agent, or engineer) into `.archmap` using `archsig record` (one-by-one or atomically via `--batch <FILE|->`). ArchSig updates line anchors and `archsig.lock` automatically:
     ```sh
     archsig record --map maps/billing.archmap --snapshot v1 \
       --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 \
       --subject inv_ok:Invoice --set subtotal=1000 --set discount=200 --set total=800
     ```
  2. Run `archsig verify --snapshot v1 -H`. Compliant snapshots return `established` (exit `0`). Subjects skipped by a `when` guard are cleanly marked `not_applicable`.
  3. Record an over-cap invoice in `v2` and run `archsig verify --snapshot v2`. ArchSig returns `refuted` (exit `1`) with 1-based source line ranges in `findings[].locations`.

## Scenario 2: Enforce Layered Architecture, Dependencies, and Fanout Caps

- **When to use**: You want to enforce structural boundaries in an `Api -> App -> Domain -> Infra` codebase—blocking `Domain -> Infra` edges, capping fanout per layer, requiring capability tags, and computing minimal cap updates when needed.
- **How it works**:
  1. **Model the architecture and record observations**: Declare layers (`data Layer`), ownership (`Owned<Module, self>`), back-references (`Ref<System>`), directed edges (`arrow Dependency`), and `Set<Text>` / `Map<Layer, Z>` in `*.atoms`, write layer order and fanout rules with `match`, `forall`, and `exists` in `*.law`, and record observed modules and edges in `*.archmap`.
  2. **Check a clean baseline**: `archsig verify --snapshot v1` returns `established` (exit `0`).
  3. **Catch forbidden edges**: `archsig verify --snapshot v2_bad_edge` returns `refuted` (exit `1`), citing `LayerRules.layered_integrity` and the exact 1-based lines of the offending dependency.
  4. **Compute a minimal cap adjustment**: `archsig solve --change LayerRules.bump_limit --snapshot v3_limit_over` returns `established` (exit `0`) with a concrete `Module.limit` update while keeping `layer` and `host` fixed.

## Scenario 3: Find Safe Repair Candidates and Minimize Edit Scope and Cost

- **When to use**: A rule is broken, only certain fields are allowed to change, and you want concrete repair options that satisfy every rule—ranked by smallest edit scope or lowest cost—before touching code.
- **How it works**:
  1. **Generate repair candidates**: `archsig solve --change Rules.fix_pair --snapshot v0` returns indexed candidates `h_...#0, #1, ...` (handling mixed `Bool`/enum + `Z`/`Q`/`Fp` parameters and nonlinear constraints).
  2. **Inspect and re-verify**: View the proposed values with `archsig show h#0`, read the full justification with `archsig explain h -H`, and double-check against all original rules with `archsig verify --on h#0`.
  3. **Minimize scope and cost**: `archsig solve --change Rules.fix_pair --snapshot v0 --optimize scope,cost` computes inclusion-minimal edit scopes and Pareto-optimal tradeoffs.

## Scenario 4: Diagnose Rejected Edits and Compare Designs for Future Requirements

- **When to use**: Your proposed fix was rejected and you want every constraint it violates; or you suspect no fix exists at all; or you want to compare two designs against an upcoming requirement change before writing code.
- **How it works**:
  1. **See every reason a fix fails**: `archsig solve --change Rules.fix_pair --snapshot v0 --why-not s.slot=val` lists every violated `fix`, `allow`, `goal`, and `invariant` without stopping at the first error (pass `=missing` to test a missing slot).
  2. **Diagnose impossible constraints and fragile overlaps**: `archsig solve --change Rules.unsat_chg --snapshot v0 --diagnose` returns machine-checked proof of unsatisfiability and the minimal conflicting rules. Even when a solution exists, it warns if overlapping rules are redundant and fragile.
  3. **Compare resilience to future changes**: `archsig solve --change Rules.fix_pair --snapshot v0 --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` compares how cleanly `Rules` and `AltRules` handle an upcoming requirement change.

## Scenario 5: Pinpoint Impact After Code Edits and Verify Internal Refactoring

- **When to use**: You edited or refactored code and want to find stale observations, list only the affected rules, compare before/after verdicts, and confirm that an internal swap behind a fixed public API stays safe.
- **How it works**:
  1. **Spot stale anchors**: `archsig status --freshness` separates pure line shifts (`line_shifted`) from edited code (`stale_content`) and exits `1`. Plain `archsig lock` never silently overwrites drifted digests.
  2. **Auto-update pure line shifts**: `archsig lock --relocate` updates moved line numbers across `.archmap` and `archsig.lock` in one atomic step.
  3. **Narrow impact and diff snapshots**: `archsig diff --impact` lists only the rules affected by edited files. After recording the new snapshot, `archsig diff v0 v1 [--snf-reuse]` shows what was fixed (`invariant_fixed`) and what regressed (`invariant_regression`).
  4. **Verify internal refactoring**: `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` checks whether swapping internals preserves every guarantee exposed by the public API.

## Scenario 6: Prioritize Conflicts Across Static Analysis, LLM Readings, and Specs

- **When to use**: Static analyzers, LLM code readings, and written specs disagree, and you want a ranked checklist so engineers inspect the most important source lines first.
- **How it works**:
  1. Record disputed or tentative readings with `--candidate`, keeping `static_analysis` and `llm_candidate` strictly separate:
     ```sh
     archsig record --map maps/cfg.archmap --snapshot v1 --candidate \
       --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 \
       --set o1.discount=10
     ```
  2. Run `archsig triage --snapshot v1`. ArchSig extracts minimal conflict sets (MUS) and ranks what to check first (`high_llm_candidate` at the top) with 1-based line ranges.
  3. After checking the cited lines, resolve the conflict with `record --remove candidate` or `record --snapshot v2 --extends v1`, then confirm the fix with `archsig diff v1 v2`.

## Scenario 7: Verify Incrementally and Check Repeated Operations or Local Fixability

- **When to use**: A codebase is too big to observe all at once. You want immediate verdicts from what is already recorded, the smallest list of what to observe next, safety checks under repeated operations, and a quick answer on whether a bug can be fixed locally without changing a public API.
- **How it works**:
  1. **Verify what you have and plan next observations**: Running `archsig verify --snapshot v_miss` with missing values returns `undetermined` (exit `2`) and `missing_slots[]`. Pass that handle to `archsig plan-obs --from <handle>` to get the smallest set of fields to observe next.
  2. **Isolate conflicting guesses**: When unverified candidates contradict each other, ArchSig extracts the minimal conflicting subset (MUS) automatically.
  3. **Check repeated operations**: `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` checks whether arbitrary sequences of updates preserve the rule—returning the safe operating region or the shortest failing sequence (for unguarded and finite-control `Bool`/finite `data`/`Option`/tuple guarded transitions).
  4. **Check if a local-only fix exists**: `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` checks whether a bug can be repaired locally without touching the public interface, or proves it impossible with exact source locations.

## Scenario 8: Disambiguate Legacy Code with Minimal Effort and Catch Integer Pitfalls

- **When to use**: Legacy code has unclear specs and multiple possible interpretations, a black-box component is known only from I/O logs, or integer-only fields (counts, cents, step sizes) reject fractional fixes.
- **How it works**:
  1. **Narrow down interpretations with minimal reads**: `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` builds a cost-ordered observation plan and adaptive decision tree. If zero branches match, ArchSig returns `empty_interpretation_fiber` (`undetermined`) instead of falsely reporting a pass.
  2. **Reconstruct a minimal model from traces**: `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` derives the smallest linear state model consistent with recorded I/O traces (`--compare` finds the shortest distinguishing input).
  3. **Catch integer-only dead ends**: `archsig solve --change CellZR.fix_z --target CellZR.odd_z` (for example `2 * z == 1` over `Z`) refuses to sneak in a fractional `Q` answer and returns `refuted` with machine-checked proof.

## Scenario 9: Enforce Consistency and ID Equivalence Across Polyglot Services

- **When to use**: Your system spans Go, TypeScript, and Rust where single-language linters cannot check cross-service rules—and you need to know whether two service-local IDs can safely be merged as aliases.
- **How it works**:
  1. **Verify across languages with one schema**: Record observations anchored to `.go`, `.ts`, and `.rs` files into `.archmap` under the same `.atoms` schema so `archsig verify` enforces one consistent rule set regardless of language.
  2. **Test alias equivalence**: Record `candidate alias u1 == b1` and run `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias`. If `when`-guards or observable behavior diverge, ArchSig rejects the merge (`refuted`) with a separating counterexample and normalization diagnostics.

## Scenario 10: Merge Team Models and Concurrent PRs, and Plan Staged Rollouts

- **When to use**: Different teams maintain separate subsystem models, multiple PRs are open at the same time, or you need a zero-downtime staged migration.
- **How it works**:
  1. **Join team models**: `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` combines subsystem snapshots into one model.
  2. **Check concurrent PR merges**: `archsig compose --merge <h1#0> <h2#0>` checks whether independent repair handles merge cleanly without breaking shared rules (supports 3+ PRs and reversible failover/symmetry protocols).
  3. **Find missing interface fields**: `archsig compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv` finds false-match counterexamples and computes the smallest set of extra fields to expose.
  4. **Plan staged rollouts**: `archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2` finds valid migration paths within concurrency and bridge limits while catching global consistency obstructions that finite prefixes miss.
  5. **Compare coarse specs vs. fine implementations**: `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` catches guard overlaps or behavioral leaks introduced when abstracting or quantizing rules.

## Scenario 11: Model-Check Concurrency and Deadlocks with TLA+ (TLC)

- **When to use**: Concurrent workers or numeric-guarded transitions might deadlock or break an invariant under certain interleavings, and you want TLC model checking without maintaining a separate hand-written TLA+ spec.
- **How it works**:
  1. **Detect the handoff automatically**: Running `archsig verify --all-words` on a `when`-guarded `operation` that depends on numeric/unbounded state (such as `d >= 1`) returns `guarded_operation_requires_model_check` (exit `2`) with a ready-to-run `tla export` suggestion.
  2. **Generate TLA+ files automatically**: `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` writes `.tla`, `.cfg` (deadlock checking on by default), and `tla-mapping.json`.
  3. **Import TLC results back**: Run TLC, then run `archsig tla ingest` to bring counterexamples (`refuted`) or bounded passes (`established` with `proof_scope.bounded = true`) back into `.archmap`. See [TLA+ Bridge](../tla/) for full details.

## Scenario 12: Design Fault-Separating Tests and Safely Reduce or Merge CI Tests

- **When to use**: You want to reuse the same Law from design to choose inputs and observation timings that distinguish target faults—or slim down a slow CI test suite without losing fault coverage.
- **How it works**:
  1. **Select impacted tests**: Run `archsig diff --impact` to pinpoint the Laws affected by a change and select only the relevant tests.
  2. **Check test reduction for blind spots**: Run `archsig plan-obs --check-fibers` to search for pairs of implementations with identical test observations but opposite compliance verdicts. Reject any reduction that yields a counterexample.
  3. **Synthesize merged test inputs**: Design combined inputs that separate multiple fault modes and verify with `archsig solve` that minimal repairs remain uniquely identifiable.
