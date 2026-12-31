---
name: archsig-spec-check
description: Verify whether a repository conforms to specifications, PRDs, architecture conventions, or coding rules using ArchSig 0.6.1. Translates requirement documents into Unified DSL schemas (*.atoms) and laws (*.law), records provenance-backed observations from static analysis and LLM code reading, runs `verify`, identifies unobserved gaps via `plan-obs`, and triages spec-vs-code conflicts via `triage`. Use when asked to audit code against a spec, PRD, design guideline, or coding standard.
compatibility: Requires a single archsig 0.6.1 binary (semantics archsig/0.6.0) matching the host OS/CPU and sibling `../_shared/` directory. No Python runtime required for core operation.
---

# ArchSig Spec Check

Verify whether a target repository conforms to user-provided specifications, PRDs, architecture conventions, or coding rules. Turn requirements into Unified DSL schemas (`*.atoms`) and design rules (`*.law`), capture code observations with strict provenance (`static_analysis` vs `llm_candidate`), and run `archsig verify`, `plan-obs`, and `triage` to produce an evidence-backed compliance report.

## 1. Resolve the CLI Binary and Workspace

Follow the 3-step binary resolution (`$ARCHSIG_BIN` -> `"$skill/../../bin/archsig"` -> `command -v archsig`) and confirm `archsig version` reports `semantics: "archsig/0.6.0"` (details: [Core Rules](../_shared/references/core-rules.md#1-binary-resolution-and-workspace-separation)). Never build the binary from source if missing.

- **Reuse an existing workspace** if the user supplies one (or a workspace already exists for the target repo).
- **Otherwise initialize a new workspace** outside the target source tree (`--root "$repo" --dir "$work/ws"`), and register initial `schemas/*.atoms`, `laws/*.law`, and `maps/*.archmap` in `archsig.workspace` before running `record` or `verify`.

## 2. Shared References to Load as Needed

- [Core Rules](../_shared/references/core-rules.md): Layer separation, 5 non-confusion rules, 4 HumanGates
- [Advanced Modeling Patterns](../_shared/references/advanced-patterns.md): High-leverage cross-boundary/coupled modeling and production scaling practices
- [Unified Inputs and DSL](../_shared/references/inputs-and-dsl.md): `*.atoms`, `*.law` (`view`, `invariant required`, `when`, `forall`, `Ref`, `Owned`, `arrow`), `*.archmap`
- [Static Analysis Intake and Conflict Triage](../_shared/references/static-analysis-intake.md): Multi-language mechanical extraction (`via static_analysis`) and `triage`
- [CLI Workflow](../_shared/references/cli-workflow.md): Exit codes, `archsig.response/1`, and `UndeterminedCode` recovery
- [Observation Discipline](../_shared/references/observation-discipline.md): Usage-context reading and test-code exclusion

## 3. Compliance Audit Workflow

### Step 1: Extract Rules from Specs / PRDs / Hardening Profiles

Read the provided specification, PRD, ADR, production hardening profile, or coding rule document and separate:

1. **Domain vocabulary (`*.atoms`)**: Entities, enums (`data`), structural edges (`Ref`, `Owned`, `arrow`), and value fields (`Z`, `Q`, `Bool`, `Text`, `Set`, `Map`). Never put verdict/conclusion fields (`is_violation`, `passes_rule`, etc.) in schemas. Start cleanly with everyday spec, layered-dependency, auth, or state-transition rules on a model that can grow into cross-service, polyglot, IaC + app hardening, and timeout/pool invariants—do not stop at isolated single-file arithmetic or raw syntax checks disconnected from Laws.
2. **Enforceable rules (`*.law`)**: Express each requirement as `invariant required` (with `when` preconditions so non-matching subjects evaluate to `not_applicable` rather than false failures) and helper `view`s. Separate production rules from experimental/comparison rules into distinct `law` modules (`--law-module`). On large nested `forall`s, lifting the outer quantifier to a parameter (`invariant check(s: System, m: Owned<Module, s>)`) scales `--jobs N` parallelism and evaluation budgets cleanly; note that `plan-obs --test-cases` and `plan-obs --coverage` (used by `$archsig-test-design`) currently cover single-entity-parameter declarations (`invariant rule(x: E)` / `operation op(x: E)` / `expose e(x: E)`), so keep rules intended for automated test-case/coverage derivation single-entity-parameter (using `Ref<Owner>` or flat fields where appropriate).
3. **Rule provenance & ambiguity gate (`adopt_required_law`)**:
   - Rules explicitly mandated by the spec/PRD or production hardening profile -> `invariant required`.
   - Implicit conventions, intentional framework dev defaults, or ambiguous clauses -> pause at `HumanGate` `adopt_required_law` before promoting them to `required`.

### Step 2: Observe the Codebase with Strict Provenance

Record only facts observed in production code (exclude test files from `observed` facts):

- **Pinpoint granularity & low-churn base origin**: Split `subject`s per file or component so `locations[]` pinpoints exact files and 1-based line ranges. Anchor the snapshot's base origin (`snapshot v1 by o_base`) to a low-churn manifest/entrypoint file (`package.json`, `Cargo.toml`, `config/manifest.yaml`) and attach per-file origins to individual subjects so future `diff --impact` and `--from-diff` QA compression stay tightly scoped.
- **Mechanical facts (`--mode observed --via static_analysis`)**: Use parsed AST, compiler, linter, type-checker, OpenAPI, Terraform/YAML, or SQL schema outputs with exact 1-based line anchors (`@ "rel/path:L1-L2"`). For 50+ subjects, stream JSONL via `archsig record --batch -` or generate `maps/*.archmap` and run `fmt` + `lock`.
- **Semantic / usage-context reading (`--via llm_candidate`)**: Use for direct code reading, grep/regex inspection, or business-intent interpretation. Conflicting `llm_candidate` writes on `static_analysis` slots are blocked automatically (`cross_origin_overwrite_blocked`, exit `65`); record tentative or conflicting readings with `--candidate --mode proposed --via llm_candidate`.
- **Never fill unobserved fields with defaults**: Leave unread fields omitted (`missing`) so `archsig` reports them explicitly rather than silently assuming `0`/`false`/`[]`.

### Step 3: Validate, Verify, and Resolve Gaps or Conflicts

```sh
"$cli" fmt --workspace "$ws/archsig.workspace" --check
"$cli" status --workspace "$ws/archsig.workspace" --freshness
"$cli" verify --workspace "$ws/archsig.workspace" --snapshot v1 [--include-optional] -H
```

Handle the verdict deterministically:

- **`established` (exit `0`)**: All checked subjects satisfy the required invariants (note any `not_applicable` rows separately from verified rows).
- **`refuted` (exit `1`)**: Extract each violation's rule name, subject, and 1-based `findings[].locations` (`path:L1-L2`).
- **`undetermined` (exit `2`)**:
  - Missing observations (`missing` / incomplete universal domain) -> run `archsig plan-obs --from <handle>` (or `record --complete` only after verifying domain completeness) to list the minimal observations needed, then observe those specific slots or report them as unverified.
  - Conflicting sources (static analysis vs LLM reading vs spec, including finite `Text` candidates) or multi-observer snapshot divergence -> run `archsig triage --snapshot v1` or `archsig triage --compare snapA snapB [...]` to extract MUS / verdict-flipping slots, pause at `confirm_observation`, and promote the human-approved choice via `archsig record --map <MAP> --adopt <triage_handle>#<idx> --snapshot <v_adopted> --extends <base>`.
  - For production hardening audits mixing blocking requirements (`invariant required`) with recommended/dev-default checks (`invariant optional`), pass `--include-optional` on `verify` (see starter asset `_shared/assets/profile-production-hardening/`).
  - Out-of-scope boundary (e.g., numeric-guarded `--all-words` -> `guarded_operation_requires_model_check`) -> report the exact `UndeterminedCode` and follow [TLA+ (TLC) Round-Trip Bridge](../_shared/references/tla-bridge.md) (`archsig tla export` -> TLC -> `archsig tla ingest`), or hand off to `$archsig-help`.

### Step 4: Deliver the Compliance Report

Present a concise, evidence-backed summary with:

1. **Checked scope**: Target revision, spec/PRD sources, workspace path, and snapshot ID.
2. **Verdict summary**: Established rules, `not_applicable` rules, and violated rules with exact `path:L1-L2` anchors.
3. **Unobserved gaps & conflicts**: Any remaining `missing` slots (`plan-obs` output) or unresolved `llm_candidate` conflicts (`triage` MUS) requiring `confirm_observation` / `adopt_required_law`.
4. **Recommended next step**:
   - To explore minimal repairs or design alternatives for violations -> hand off to [archsig-design-explore](../archsig-design-explore/SKILL.md).
   - To re-check future PRs/local edits against this workspace -> hand off to [archsig-diff-check](../archsig-diff-check/SKILL.md).
