---
name: archsig-observe
description: Read a repository's implementation and requirement sources to create, reuse, or update ArchSig 0.6.0 Unified DSL inputs (archsig.workspace, .atoms, .law, .archmap) with provenance anchors, bulk or incremental `archsig record`, strict `archsig lock` freshness recovery, all 16 ArchSig CLI commands (including `explain` and `tla export`/`ingest`), and structural assets. Use when asked to model architecture semantics, verify design rules against code, explore repairs or staged migrations, triage conflicting sources, check TLA+ reachability, or re-verify changes with ArchSig.
compatibility: Requires a single archsig 0.6.0 binary (semantics archsig/0.6.0) matching the host OS/CPU. No Python runtime required for core operation.
---

# ArchSig Observe

Read a target repository's implementation in usage context together with what the user wants to understand or change. Create or update Unified DSL inputs—workspace (`archsig.workspace`), schema (`*.atoms`), design rules (`*.law`), and observations (`*.archmap`)—and drive `archsig` 0.6.0 (with the built-in **SHIGURE** algebraic and constraint solver engine) for rule verification, repair search, multi-change composition, conflict triage, freshness tracking, impact analysis, revision diffing, and TLA+ bridging.

## 1. Resolve the CLI Binary and Separate Workspace Paths

Anchor `skill` to the directory containing this `SKILL.md`, keep `work` outside the target source tree (`--root`), and resolve `cli` in strictly three steps:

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

- Confirm `format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`, and `"version": "0.6.0"`.
- If the binary is missing or incompatible across all three steps, report it as unverified; never build the binary from source on your own.
- Resolve relative Markdown links from this file and bundled examples from `$skill/assets/`. Keep verification scripts pure POSIX `sh`/`awk`/`grep` (no Python).

## 2. Reference Map

Load only the reference guide needed for the current step:

| Task | Reference |
| --- | --- |
| All 16 CLI commands, flags, `archsig.response/1`, 10 exit codes, 4-category recovery playbook for all 26 `UndeterminedCode`s, `--limit KEY=N` | [CLI Workflow](references/cli-workflow.md) |
| Unified DSL grammar & complete `Ref`/`Owned`/`arrow`/`Set`/`Map`/`forall`/`match` examples, 7 Law primitives, contextual field names, `fmt` | [Unified Inputs and DSL](references/inputs-and-dsl.md) |
| Natural-language goal -> DSL & command chain routing across the 6 compute commands | [Goal Routing and SHIGURE Operation](references/shigure-routing.md) |
| Usage-context observation, 4-stage `lock` recovery (`--relocate` vs `--anchor` `--rehash`), `diff --impact` / `diff s1 s2` | [Observation Discipline](references/observation-discipline.md) |
| Mechanical static-analyzer extraction recipes (Rust, TS/JS, Python, Go, OpenAPI/SQL) & `record --candidate` -> `triage` | [Static Analysis Intake and Conflict Triage](references/static-analysis-intake.md) |
| Guarded operations, exportable subset, TLC command line, `TlcCheckRecord`, 4 ingestion outcomes (`tla export`/`ingest`) | [TLA+ (TLC) Bridge](references/tla-bridge.md) |
| Post-`init` bootstrap, scale-based capture (`record --batch` vs single `record`), `compose` workflows | [Common Loop and Model Assembly](references/common-loop.md) |

## 3. Layer Boundaries and Non-Negotiable Rules

Keep inputs strictly separated by layer (referenced across all guides without duplication):

| Layer | Put Here | Never Put Here |
| --- | --- | --- |
| **Schema (`*.atoms`)** | Code-independent vocabulary, types, doc strings, `owned by`, `align` | Observed values, verdicts, SHA-256 digests, conclusion identifiers |
| **Design Rules (`*.law`)** | The 7 primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) | Hard-coded snapshot measurements, solver handles, raw matrices |
| **Observations (`*.archmap`)** | Facts with 1-based line anchors (`@ "rel/path:L1-L2"`), `mode`, `via`; `candidate`, `interpretation`, `trace` | Conclusion identifiers (`is_violation`, etc.), confirmation costs, SHA-256, byte offsets, test files |
| **Lock (`archsig.lock`)** | CLI-managed schema digest, file SHA-256, `byte_span`, excerpt digest | Manual edits or blind overwrites of drifted anchors |
| **Compute Engine (`archsig`)** | Unified IR, automatic backend selection & re-evaluation, typed handles, evidence JSON | Treating model checks (`exact_algebraic_model`) as runtime code proof; silent `missing` fill |

Strict rules and the **5 Non-Confusion Rules**:

1. **Separate `Origin.mode` (`observed`/`proposed`/`specification`) from `Origin.kind` (`static_analysis`/`runtime_observation`/`llm_candidate`/`human_adopted`)**: Use `via static_analysis` only for parsed AST/compiler/linter/type-checker outputs with exact source spans; use `via llm_candidate` for direct code reading or grep/regex searches (never label unexecuted inspection `static_analysis` or unconfirmed `human_adopted`).
2. **Unobserved (`missing` / omitted) != `0` / `false` / `[]` / `none`**: Never synthesize defaults for unread fields; never mix unconfirmed `required` target laws into candidates.
3. **Model-level solution != point on nonlinear `Q`/`Z`**: Nonlinear existence outside supported algebraic kernels returns `undetermined` (`nonlinear_point_existence_out_of_scope`), never heuristic guessing.
4. **Multiple solutions != `refuted`, and empty interpretation fiber != universal truth**: Multiple feasible candidates return `established` (`h#0, h#1, ...`); 0 consistent interpretation branches return `undetermined` (`empty_interpretation_fiber`, `vacuously_true_empty_fiber: true`).
5. **Model re-evaluation (`exact_algebraic_model` / `bounded_model_check`) != real-code proof**: Always apply approved edits to real source, `record` a new snapshot (`v2 extends v1`), `diff`, and run real tests.

- **Clean identifiers without workarounds**: Reject conclusion identifiers (`conclusion_injection`, exit `65`) and putting `fix`ed fields in `allow`. Exclude test code from `observed` facts. Contextual keywords (`version`, `count`, `cost`, `phase`, `limit`, `origin`, etc.) are valid entity/arrow field names directly—do not rename them artificially.

## 4. Standard Workflow

### Step 1: Frame the Request and Bootstrap the Workspace

Structure the task into four explicit parts:

1. **Current implementation**: Operations, shared state, and structural edges (`Ref`, `Owned`, `arrow`) at a fixed revision.
2. **Preserved design rules (`invariant required`)**: Behavioral invariants (`required` laws trace to specifications or human adoption).
3. **Permitted changes (`change`)**: Modifiable slots/parameters (`fix` everything else).
4. **Target condition**: Verification, minimal repair/optimization, concurrent merge, triage, or staged migration.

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

- Every command emits deterministic single-line JSON (`archsig.response/1`) on `stdout` (`--jobs N` stays byte-identical to `N=1`). Follow `next_actions[]` and `proof_scope`; see [CLI Workflow](references/cli-workflow.md) for exit codes and `UndeterminedCode` recovery.

### Step 4: 4-Stage Freshness Recovery and Post-Edit Diff

After source files change, follow this strict 4-stage discipline (never overwrite `stale_content` anchors blindly):

1. Detect drift and impact: `archsig status --freshness` and `archsig diff --impact`.
2. Relocate pure line shifts: run `archsig lock --relocate` when anchors are `line_shifted`.
3. Inspect each `stale_content` anchor in source code:
   - If observed semantics/values changed -> record `v2 extends v1` (`archsig record --snapshot v2 --extends v1 ...`).
   - Only if verified unchanged semantically -> rehash that exact anchor: `archsig lock --rehash --anchor "rel/path:L1-L2"`.
   - **Do not run bare `archsig lock --rehash` without `--anchor`** unless a human explicitly reviewed and approved all drifted anchors.
4. Compare revisions: `archsig diff v1 v2`.

## 5. Known Boundaries and the 4 Human Decision Gates

- **Boundaries returning `undetermined` (exit `2`) instead of approximating**: linear `Z` inequalities (`integer_inequality_out_of_scope`), nonlinear `Q`/`Z` point existence (`nonlinear_point_existence_out_of_scope`), `verify --all-words` on numeric/unbounded `when`-guarded `operation`s (`guarded_operation_requires_model_check` -> run `tla export`, whereas purely finite-control `Bool`/enum guards with polynomial numeric updates are decided directly), unbounded migration (`unbounded_search_out_of_scope`), SHIGURE resource limits (`resource_limit_exceeded` -> `--limit KEY=N` or decompose).
- **Pause for human approval at the 4 `HumanGate`s (`next_actions[].gate`)**:
  1. `adopt_required_law`: promote an observed rule/convention into an enforced `invariant required`.
  2. `confirm_observation`: confirm a `via llm_candidate` reading or adjudicate conflicting `candidate`s.
  3. `review_constraints_or_scope`: relax invariants, change scope, or resource limits on `refuted`/`undetermined`.
  4. `choose_among_solutions`: select among valid repair candidates (`h#0, h#1, ...`), minimal scopes, or observation plans.

## 6. Bundled Unified DSL Assets and Smoke Verification

Run [verify-assets.sh](scripts/verify-assets.sh) in an isolated temp directory (never inside `$skill`) to verify all 10 use-case fixtures, separated `--root`/`--dir` `init`/`record --batch`/`tla export`+`ingest`, targeted `--rehash --anchor`, negative contracts, and Markdown relative links:

```sh
sh "$skill/scripts/verify-assets.sh" "$cli" "$work/verify-assets"
```

- **UC-1 Basic rules & `record`/`lock`**: [uc1-basic-rules](assets/uc1-basic-rules/archsig.workspace) ([billing.atoms](assets/uc1-basic-rules/schemas/billing.atoms) / [billing.law](assets/uc1-basic-rules/laws/billing.law) / [billing.archmap](assets/uc1-basic-rules/maps/billing.archmap))
- **UC-2 Missing slots, partial eval, `--all-words`, `--closed-scope`**: [uc2-partial-safety-closed](assets/uc2-partial-safety-closed/archsig.workspace)
- **UC-3 Repair search, `verify --on`, `--optimize`, `--future-req`**: [uc3-solve-optimize-future](assets/uc3-solve-optimize-future/archsig.workspace)
- **UC-4 Line shift, `--rehash --anchor`, `diff --impact`, non-trivial `--internal-replace`**: [uc4-freshness-diff-replace](assets/uc4-freshness-diff-replace/archsig.workspace)
- **UC-5 Conflict triage, candidate removal, before/after diff**: [uc5-triage-conflicts](assets/uc5-triage-conflicts/archsig.workspace)
- **UC-6 Multi-owner assembly, PR merge, visibility, migration**: [uc6-compose-migrate](assets/uc6-compose-migrate/archsig.workspace)
- **UC-7 Polyglot anchor invariance and alias analysis**: [uc7-multilang-aliases](assets/uc7-multilang-aliases/archsig.workspace)
- **UC-8 Guarded transitions, TLA+ export, TLC log ingest**: [uc8-tla-bridge](assets/uc8-tla-bridge/archsig.workspace)
- **UC-9 Adaptive observation, empty fiber, minimal realization, integer obstructions**: [uc9-plan-obs-trace-int](assets/uc9-plan-obs-trace-int/archsig.workspace)
- **UC-10 Layered architecture (`Ref`, `Owned`, `arrow`, `Set`, `Map`, `forall`/`exists`, `match`)**: [uc10-layered-architecture](assets/uc10-layered-architecture/archsig.workspace)
- **Negative contracts (JSON / legacy DSL / conclusion injection)**: [invalid-json-input.atoms](assets/negatives/invalid-json-input.atoms) / [legacy-invalid.law](assets/negatives/legacy-invalid.law) / [conclusion-injection.atoms](assets/negatives/conclusion-injection.atoms)
