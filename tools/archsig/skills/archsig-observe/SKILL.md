---
name: archsig-observe
description: All-in-one ArchSig 0.6.1 SKILL for full-lifecycle codebase modeling, Unified DSL authoring (archsig.workspace, .atoms, .law, .archmap), bulk or incremental `archsig record` (including `--on` handle materialization), strict `archsig lock` freshness recovery, all 16 CLI commands (including `explain`, `compose --assemble/--migrate`, `plan-obs --from-trace/--test-cases`, `verify --from-diff`, and `tla export`/`ingest`), and bundled asset verification. Use for cross-cutting tasks, large initial modeling, TLA+ bridging, multi-service assembly, or when a request spans multiple workflows; for focused daily workflows, prefer `archsig-spec-check`, `archsig-diff-check`, `archsig-test-design`, `archsig-design-explore`, `archsig-visualize`, or `archsig-help`.
compatibility: Requires a single archsig 0.6.1 binary (semantics archsig/0.6.0) matching the host OS/CPU and sibling `../_shared/` directory. No Python runtime required for core operation.
---

# ArchSig Observe (Integrated All-in-One SKILL)

Read a target repository's implementation in usage context together with what the user wants to understand or change. Create or update Unified DSL inputs—workspace (`archsig.workspace`), schema (`*.atoms`), design rules (`*.law`), and observations (`*.archmap`)—and drive all 16 `archsig` 0.6.1 commands (powered by the **SHIGURE engine**).

> **When to use specialized SKILLs instead**:
> - Checking code against specs, PRDs, or coding rules -> [archsig-spec-check](../archsig-spec-check/SKILL.md)
> - Checking PR or local diffs against an existing workspace -> [archsig-diff-check](../archsig-diff-check/SKILL.md)
> - Deriving Law-driven QA test specifications, coverage diagnostics, or PR/TLC regressions -> [archsig-test-design](../archsig-test-design/SKILL.md)
> - Exploring repair plans, design alternatives, or staged migrations -> [archsig-design-explore](../archsig-design-explore/SKILL.md)
> - Visualizing how code implements Laws in a standalone Layer 1 + Layer 2+ HTML diagram -> [archsig-visualize](../archsig-visualize/SKILL.md)
> - Read-only guidance, SKILL selection, or troubleshooting -> [archsig-help](../archsig-help/SKILL.md)
> - Stay in **`archsig-observe`** for cross-cutting workflows, large initial modeling, TLA+ bridging (`tla export`/`ingest`), multi-service assembly (`compose --assemble`), or trace realization (`plan-obs --from-trace`).

## 1. Resolve the CLI Binary and Separate Workspace Paths

Anchor `skill` to the directory containing this `SKILL.md`, keep `work` outside the target source tree (`--root`), and resolve `cli` in strictly three steps (canonical spec: [Core Rules](../_shared/references/core-rules.md)):

1. **Explicit path / env**: user-supplied path or `$ARCHSIG_BIN`
2. **Bundle-relative**: `"$skill/../../bin/archsig"` (or `"$bundle/bin/archsig"`; `.exe` on Windows)
3. **`$PATH` lookup**: `command -v archsig`

```sh
skill='/path/to/skills/archsig-observe'
repo='/path/to/target-repo'
work='/path/to/observation-output'

if [ -n "${ARCHSIG_BIN:-}" ] && [ -x "$ARCHSIG_BIN" ]; then
  cli=$ARCHSIG_BIN
elif [ -x "$skill/../../bin/archsig" ]; then
  cli="$skill/../../bin/archsig"
else
  cli=$(command -v archsig 2>/dev/null || true)
fi

[ -n "$cli" ] && "$cli" version
```

- Confirm `format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`, and `"version": "0.6.1"`.
- If the binary is missing or incompatible across all three steps, report it as unverified; never build the binary from source on your own.
- Resolve relative Markdown links from this file and bundled examples from `$skill/../_shared/assets/`. Keep verification scripts pure POSIX `sh`/`awk`/`grep` (no Python).

## 2. Shared Reference Map

Load only the shared reference guide needed for the current step:

| Task | Reference |
| --- | --- |
| Canonical binary resolution, layer separation, 5 non-confusion rules, 4-stage freshness guardrail, 4 HumanGates | [Core Rules](../_shared/references/core-rules.md) |
| Growing from everyday basics into advanced patterns (coupled repair, 3+ PR merge, IaC + app hardening, impossibility proofs) & production scaling practices | [Advanced Modeling Patterns](../_shared/references/advanced-patterns.md) |
| All 16 CLI commands, flags, `archsig.response/1`, 10 exit codes, 4-category recovery playbook for all 26 `UndeterminedCode`s, `--limit KEY=N` | [CLI Workflow](../_shared/references/cli-workflow.md) |
| Unified DSL grammar & complete `Ref`/`Owned`/`arrow`/`Set`/`Map`/`forall`/`match` examples, 7 Law primitives, contextual field names, `fmt` | [Unified Inputs and DSL](../_shared/references/inputs-and-dsl.md) |
| Natural-language goal -> DSL & command chain routing across the 6 compute commands | [Goal Routing and SHIGURE Operation](../_shared/references/shigure-routing.md) |
| Usage-context observation, 4-stage `lock` recovery (`--relocate` vs `--anchor` `--rehash`), `diff --impact` / `diff s1 s2` | [Observation Discipline](../_shared/references/observation-discipline.md) |
| Mechanical static-analyzer extraction recipes (Rust, TS/JS, Python, Go, OpenAPI/SQL) & `record --candidate` -> `triage` | [Static Analysis Intake and Conflict Triage](../_shared/references/static-analysis-intake.md) |
| Guarded operations, exportable subset, TLC command line, `TlcCheckRecord`, 6 ingestion outcomes (`tla export`/`ingest`) | [TLA+ (TLC) Bridge](../_shared/references/tla-bridge.md) |
| Post-`init` bootstrap, scale-based capture (`record --batch` vs single `record`), `compose` workflows | [Common Loop and Model Assembly](../_shared/references/common-loop.md) |

## 3. Non-Negotiable Rules (Summary)

Full definitions live in [Core Rules](../_shared/references/core-rules.md). Always enforce:

- **Strict layer separation**: `*.atoms` (code-independent vocabulary), `*.law` (7 primitives only), `*.archmap` (1-based line-anchored facts; no test files, no conclusion identifiers), `archsig.lock` (CLI-managed only).
- **5 Non-Confusion Rules**:
  1. Separate `Origin.mode` (`observed`/`proposed`/`specification`) from `Origin.kind` (`static_analysis`/`runtime_observation`/`llm_candidate`/`human_adopted`).
  2. Unobserved (`missing` / omitted) != `0` / `false` / `[]` / `none`.
  3. Model-level solution != point on nonlinear `Q`/`Z`.
  4. Multiple solutions != `refuted`, and empty interpretation fiber != universal truth.
  5. Model re-evaluation (`exact_algebraic_model` / `bounded_model_check`) != real-code proof.
- **No bare `archsig lock --rehash`**: inspect `stale_content` anchors individually and rehash only verified-unchanged anchors with `--anchor "rel/path:L1-L2"`.
- **Pause at the 4 `HumanGate`s**: `adopt_required_law`, `confirm_observation`, `review_constraints_or_scope`, `choose_among_solutions`.

## 4. Standard Workflow

### Step 1: Frame the Request and Bootstrap the Workspace

Structure the task into four explicit parts:

1. **Current implementation**: Operations, shared state, and structural edges (`Ref`, `Owned`, `arrow`) at a fixed revision.
2. **Preserved design rules (`invariant required`)**: Behavioral invariants (`required` laws trace to specifications or human adoption).
3. **Permitted changes (`change`)**: Modifiable slots/parameters (`fix` everything else).
4. **Target condition**: Verification, minimal repair/optimization, concurrent merge, triage, TLA+ check, or staged migration.

For a new workspace, run `archsig init`. Because `archsig init` creates an empty `archsig.workspace` (`schemas []; laws []; maps [];`), create and register your initial `*.atoms`, `*.law`, and `*.archmap` files in `archsig.workspace` before running `archsig record` or compute commands (otherwise `missing_inputs`, exit `65`).

```sh
"$cli" init --name ServiceAudit --root "$repo" --dir "$work/ws"
# Create schemas/service.atoms, laws/service.law, maps/service.archmap and list them in "$work/ws/archsig.workspace"
```

### Step 2: Choose Scale-Appropriate Observation Capture

- **Small / incremental updates (< ~20 facts or delta edits)**: use single `archsig record` (with atomic schema type-checking and `archsig.lock` updates).
- **Large initial capture (50–100+ subjects / static-analyzer bulk output)**: generate `maps/*.archmap` directly from structured analyzer output OR stream JSON/JSONL records in one transaction via `archsig record --batch <FILE|->`, then run `"$cli" fmt`, `"$cli" lock`, and `"$cli" status --freshness`.

```sh
# Incremental single record
"$cli" record --workspace "$work/ws/archsig.workspace" \
  --map maps/service.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis \
  --at src/service.rs:10-28 \
  --subject svc_main:Service --set enabled=true --set limit=100

# Bulk JSONL batch record from stdin (`--locked` not allowed with record)
"$cli" record --workspace "$work/ws/archsig.workspace" \
  --map maps/service.archmap --snapshot v1 --batch - < facts.jsonl
```

### Step 3: Validate, Compute, and Chain Handles

```sh
"$cli" fmt --workspace "$work/ws/archsig.workspace" --check
"$cli" status --workspace "$work/ws/archsig.workspace" --freshness
"$cli" verify --workspace "$work/ws/archsig.workspace" --snapshot v1 -H
"$cli" solve --workspace "$work/ws/archsig.workspace" --change Rules.adjust --snapshot v1
"$cli" verify --workspace "$work/ws/archsig.workspace" --on h_sol_XXXXXX#0
```

- Every command emits deterministic single-line JSON (`archsig.response/1`) on `stdout` (`--jobs N` stays byte-identical to `N=1`). Follow `next_actions[]` and `proof_scope`; see [CLI Workflow](../_shared/references/cli-workflow.md) for exit codes and `UndeterminedCode` recovery.

### Step 4: 4-Stage Freshness Recovery and Post-Edit Diff

After source files change, follow the 4-stage guardrail in [Core Rules](../_shared/references/core-rules.md#4-4-stage-freshness-recovery-guardrail):

1. `archsig status --freshness` and `archsig diff --impact`
2. `archsig lock --relocate` for pure `line_shifted` anchors
3. Inspect each `stale_content` anchor -> record `v2 extends v1` if semantics changed, or `archsig lock --rehash --anchor "rel/path:L1-L2"` only if verified unchanged
4. `archsig diff v1 v2`

## 5. Bundled Unified DSL Assets and Smoke Verification

Run [verify-assets.sh](../_shared/scripts/verify-assets.sh) in an isolated temp directory (never inside `skills/`) to verify all 12 use-case fixtures, the Production Hardening profile starter asset, separated `--root`/`--dir` `init`/`record --batch`/`tla export`+`ingest`, targeted `--rehash --anchor`, negative contracts, and Markdown relative links across all 7 SKILLs:

```sh
sh "$skill/../_shared/scripts/verify-assets.sh" "$cli" "$work/verify-assets"
```

- **UC-1 Basic rules & `record`/`lock`**: [uc1-basic-rules](../_shared/assets/uc1-basic-rules/archsig.workspace) ([billing.atoms](../_shared/assets/uc1-basic-rules/schemas/billing.atoms) / [billing.law](../_shared/assets/uc1-basic-rules/laws/billing.law) / [billing.archmap](../_shared/assets/uc1-basic-rules/maps/billing.archmap))
- **UC-2 Missing slots, partial eval, `--all-words`, `--closed-scope`**: [uc2-partial-safety-closed](../_shared/assets/uc2-partial-safety-closed/archsig.workspace)
- **UC-3 Repair search, `verify --on`, `--optimize`, `--future-req`**: [uc3-solve-optimize-future](../_shared/assets/uc3-solve-optimize-future/archsig.workspace)
- **UC-4 Line shift, `--rehash --anchor`, `diff --impact`, non-trivial `--internal-replace`**: [uc4-freshness-diff-replace](../_shared/assets/uc4-freshness-diff-replace/archsig.workspace)
- **UC-5 Conflict triage, candidate removal, before/after diff**: [uc5-triage-conflicts](../_shared/assets/uc5-triage-conflicts/archsig.workspace)
- **UC-6 Multi-owner assembly, PR merge, visibility, migration**: [uc6-compose-migrate](../_shared/assets/uc6-compose-migrate/archsig.workspace)
- **UC-7 Polyglot anchor invariance and alias analysis**: [uc7-multilang-aliases](../_shared/assets/uc7-multilang-aliases/archsig.workspace)
- **UC-8 Guarded transitions, TLA+ export, TLC log ingest**: [uc8-tla-bridge](../_shared/assets/uc8-tla-bridge/archsig.workspace)
- **UC-9 Adaptive observation, empty fiber, minimal realization, integer obstructions**: [uc9-plan-obs-trace-int](../_shared/assets/uc9-plan-obs-trace-int/archsig.workspace)
- **UC-10 Layered architecture (`Ref`, `Owned`, `arrow`, `Set`, `Map`, `forall`/`exists`, `match`)**: [uc10-layered-architecture](../_shared/assets/uc10-layered-architecture/archsig.workspace)
- **UC-11 Coupled non-regression repair (`--why-not` -> `solve`), 3-branch Borromean PR merge (`--law-module`), and `Z` impossibility (`--diagnose --rational-relax`)**: [uc11-coupled-borromean-repair](../_shared/assets/uc11-coupled-borromean-repair/archsig.workspace)
- **UC-12 Cross-domain Terraform + K8s YAML + TS hardening, `--coverage` blind spots, diff-scoped QA compression, and cross-origin overwrite guard**: [uc12-cross-domain-hardening](../_shared/assets/uc12-cross-domain-hardening/archsig.workspace)
- **Production Hardening Profile (`verify --include-optional` blocking required vs advisory optional)**: [profile-production-hardening](../_shared/assets/profile-production-hardening/archsig.workspace)
- **Negative contracts (JSON / legacy DSL / conclusion injection)**: [invalid-json-input.atoms](../_shared/assets/negatives/invalid-json-input.atoms) / [legacy-invalid.law](../_shared/assets/negatives/legacy-invalid.law) / [conclusion-injection.atoms](../_shared/assets/negatives/conclusion-injection.atoms)
