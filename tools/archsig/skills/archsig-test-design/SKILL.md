---
name: archsig-test-design
description: Law-driven QA test design, coverage gap diagnosis, diff/TLA+ regression planning, and failure-to-repair debugging with ArchSig 0.6.1. Derives framework-agnostic Given/When/Then test specifications (boundary on/off-points, equivalence partitions, guard pass/reject, minimal single-invariant negative cases, transition sequences, and TLC counterexample scenarios) via `plan-obs --test-cases` / `--coverage` / `--from-diff` / `--from-tla`, translates them into the target repository's test code or QA checklist without coupling code generation into the ArchSig binary, and diagnoses test failures with `--observe` + `--goal repair`.
compatibility: Requires a single archsig 0.6.1 binary (semantics archsig/0.6.0) matching the host OS/CPU and sibling `../_shared/references/` directory. Does not add language-specific test generators to ArchSig.
---

# ArchSig Test Design & Law-Driven QA (`$archsig-test-design`)

Derive rigorous, Evaluator-verified QA test specifications directly from Unified Laws (`.atoms` / `.law` / `.archmap`), detect blind spots in current tests/observations, convert specifications loosely into repository-native automated tests or manual QA checklists, and narrow down root causes + minimal repairs when tests fail.

## 1. Core Principles (Strict Loose Coupling)

Read [Core Rules](../_shared/references/core-rules.md) and [CLI Workflow](../_shared/references/cli-workflow.md) before running commands.

- **ArchSig outputs framework-agnostic Given/When/Then specifications only** (`evidence` JSON and `-H` Markdown test design tables). Never hardcode language-specific test codegen inside ArchSig.
- **The AI agent translates specifications into the target repo's test framework** (Rust `#[test]`, TypeScript Vitest/Jest, Python pytest, Go `testing`, or a PR QA Markdown checklist) while preserving each case's `ID`, `law_decl`, `observed_slots`, and `source_anchors`.
- **Fail-closed honesty**: Never fabricate test expectations for `omitted_cases[]` (`unbounded_or_nonlinear_predicate` / `unobserved_dependency`) or `unmodeled_changed_path` warnings. Observe missing slots (`record`) or widen the model first.
- **Strict provenance separation**: Real test outcomes observed by running code or reading files are recorded as `observed` (`runtime_observation` / `static_analysis` / `llm_candidate`); hypothesized failures belong in `interpretation` (`proposed`).

## 2. Authoritative References

- [QA Workflow Playbook](references/qa-workflow-playbook.md): Step-by-step recipes for full Law QA, PR diff regression planning, TLC counterexample regression, coverage gap closure, and failure-to-repair debugging
- [Advanced Modeling Patterns](../_shared/references/advanced-patterns.md): Cross-domain hardening, low-churn snapshot base origins for tight `--from-diff` QA compression, and production scaling practices
- [Goal Routing and SHIGURE Operation](../_shared/references/shigure-routing.md): Command chains for test design, observation planning, and repair
- [CLI Workflow](../_shared/references/cli-workflow.md): All 16 commands, flags, exit codes, and `UndeterminedCode` recovery
- [TLA+ (TLC) Bridge](../_shared/references/tla-bridge.md): Running TLC on guarded operations and ingesting counterexamples for `--from-tla`

## 3. End-to-End QA Workflow

### Step 1: Derive Structured Test Specifications from Laws
Choose the entry point matching the task:

1. **Full Law QA suite (design / feature completion)**:
   ```sh
   archsig plan-obs --test-cases --snapshot <SNAP> -H
   ```
   Generates Evaluator-verified cases across single-entity-parameter declarations (`invariant rule(x: E)` / `operation op(x: E)`):
   - `boundary_on_point` / `boundary_off_point` (inequalities & equalities)
   - `enum_partition` (`data` enum constructor equivalence classes)
   - `minimal_negative` (exclusively violates 1 `invariant required` while all others hold)
   - `guard_pass` / `guard_reject` (`operation` `when` guard boundaries)
   - `transition_sequence` (minimal reachable multi-step operation sequences)

   > **Parameter scope**: `--test-cases` and `--coverage` currently target single-entity-parameter declarations (`invariant` / `operation` / `expose`); multi-entity-parameter declarations (e.g., `(s: System, m: Owned<Module, s>)`) are recorded in `omitted_cases[]` rather than fabricated. If QA test/coverage derivation is a primary goal, model those rules on a single entity parameter (e.g., via `Ref<Owner>` or flat fields).

2. **PR / Diff minimal QA regression plan**:
   ```sh
   # Prefer hunk-level precision via unified diff (or use --changed <path1> ...):
   git diff -U0 | archsig diff --impact --changed-diff -
   archsig plan-obs --test-cases --from-diff <diff_handle> --snapshot <SNAP> -H
   ```
   Scopes test cases strictly to impacted `invariant` / `operation` declarations and carries over `unmodeled_changed_path` warnings for files lacking `.archmap` anchors. **Modeling tip**: anchor the snapshot's base origin (`snapshot <SNAP> by o_base`) to a low-churn manifest file (and attach per-file origins to individual `subject`s) so editing a feature file does not fan out `--from-diff` to unrelated Laws.

3. **TLC counterexample regression scenario**:
   ```sh
   archsig plan-obs --test-cases --from-tla <tla_ingest_handle> -H
   ```
   Converts multi-step `trace_steps[]` from `tla ingest` into a reproducible Given/When/Then `tla_counterexample_regression` case.

### Step 2: Audit Specification Coverage (Find Test Blind Spots)
```sh
archsig plan-obs --coverage --snapshot <SNAP> [--expose <DECL>...] [--interpretation <ID>] [--goal detect|decide|repair|identify] [--change <DECL>]
```
- Targets single-entity-parameter `invariant` / `operation` / `expose` declarations (`TC-XX` IDs match `--test-cases` for the primary subject; additional subjects checked during coverage use `COV-XX`).
- Exit `0` (`established`): All checked invariants, `when` guards, and fault hypotheses are observable and fiber-separated.
- Exit `1` (`refuted`): Inspect `findings[]` (`coverage_gap`: `fiber_unseparated`) and `candidates[]` (`coverage_recommendation` with minimum `observe_cost`) to see which observation/assertion to add.
- Exit `2` (`undetermined`): Observe listed `missing_slots[]` (and `archsig record`) or inspect out-of-scope/untested items (`untested_boundary` / `untested_branch`) in `certificates.coverage_diagnosis` before re-running.

### Step 3: Materialize into Repo Tests or Manual QA Table
- **Automated tests**: Map each `TC-XX` candidate from `evidence` (`certificates.test_cases.cases[]`) into the repository's native test framework. Keep `TC-XX` and `law_decl` in test names/comments for traceability.
- **Manual / PR QA sheet**: Use the `-H` Markdown table directly (`| ID | Category | Law | Given | When | Then | Observed Slots | Anchors |`), appending any `omitted_cases[]` and `unmodeled_changed_path` warnings as explicit manual review notes.

### Step 4: Execute, Record, and Debug Failures (`--observe` -> 2nd Move -> Minimal Repair)
When a generated test fails in real execution:
1. Record observed values with `archsig record` (and keep `archsig lock --check` fresh).
2. Model competing root-cause hypotheses in an `interpretation` + repair `change`, then run adaptive diagnosis:
   ```sh
   archsig plan-obs --interpretation <HYP> --change <Law.fix> --goal repair --adaptive
   ```
3. Feed actual test/probe measurements into multi-round narrowing:
   ```sh
   archsig plan-obs --from <plan_obs_handle> --observe <slot_or_view>=<val>
   ```
4. Once `goal_decided: true`, ArchSig decodes the common minimal repair (`common_minimal_repair`, independently re-evaluated across all remaining branches). Verify it directly:
   ```sh
   archsig verify --snapshot <SNAP> --on <repair_handle>#0
   ```
