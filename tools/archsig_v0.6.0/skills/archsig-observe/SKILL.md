---
name: archsig-observe
description: Read a repository's implementation and requirement sources to create, reuse, or update ArchSig 0.6.0 unified DSL inputs (archsig.workspace, .atoms, .law, .archmap) with provenance anchors, then drive all 15 ArchSig CLI commands (init, fmt, lock, status, record, verify, solve, compose, triage, plan-obs, diff, show, tla export/ingest, version/help) using the built-in SHIGURE solver engine for architecture verification, repair search, multi-PR composition, source triage, freshness checks, impact analysis, and optional TLA+ (TLC) round-trip verification. Use when asked to model architecture semantics, verify design rules against code, explore repairs or staged migrations, triage conflicting sources, or re-verify changes with ArchSig.
compatibility: Requires a single archsig 0.6.0 binary (semantics archsig/0.6.0) matching the host OS/CPU. No Python or external runtime required.
---

# ArchSig Observe

Read a target repository's implementation in usage context together with what the user wants to understand or change. Create or update Unified DSL inputs—workspace (`archsig.workspace`), schema (`*.atoms`), design rules (`*.law`), and observations (`*.archmap`)—and run the `archsig` 0.6.0 binary (with the built-in **SHIGURE** algebraic and constraint solver engine) for rule verification, repair search, multi-change composition, conflict triage, source freshness checks, impact analysis, and revision diffing.

## 1. Verify the Bundle and CLI

Anchor `skill` to this file's directory, `cli` to the user-supplied binary, and `work` to a writable output directory kept separate from the target source tree.

```sh
bundle='/path/to/extracted-bundle'
work='/path/to/observation-output'
skill="$bundle/skills/archsig-observe"
cli="$bundle/bin/archsig"
"$cli" version
```

- Confirm `format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`, and `"version": "0.6.0"` (`archsig.exe` on Windows).
- When using a local build, point `cli` directly to the specified `archsig` binary.
- If the binary is missing or incompatible, report it as unverified; do not search other paths or build a binary on your own.
- Resolve relative links from this file and bundled assets from `$skill/assets/`. Do not use Python.

## 2. When to Read Reference Guides

Load only the reference guide needed for the current step:

| Task | Reference |
| --- | --- |
| All 15 CLI commands, global flags, handle chaining, `archsig.response/1`, 10 exit codes, 26 `UndeterminedCode` values, and 50 SHIGURE limits | [CLI Workflow](references/cli-workflow.md) |
| The 5 Unified DSL file types (`.workspace`/`.atoms`/`.law`/`.archmap`/`archsig.lock`), 7 Law primitives, `Origin` modes/methods, `candidate`/`interpretation`/`trace`, and `archsig fmt` | [Unified Inputs and DSL](references/inputs-and-dsl.md) |
| Choosing among the 6 compute commands (`verify`/`solve`/`compose`/`triage`/`plan-obs`/`diff`), automatic backend selection, and applicability boundaries | [Goal Routing and SHIGURE Operation](references/shigure-routing.md) |
| Reading code in usage context, `archsig lock` freshness (`--relocate`/`--rehash`/`--locked`), `diff --impact`, alias analysis, and the 5 non-confusion rules | [Observation Discipline](references/observation-discipline.md) |
| Importing facts from existing static analysis tools (`static_analysis`), preventing conclusion injection, and triaging `candidate` conflicts | [Static Analysis Intake and Conflict Triage](references/static-analysis-intake.md) |
| Exporting guarded operations to TLA+ (TLC) (`tla export`) and ingesting counterexample/pass logs (`tla ingest`) | [TLA+ (TLC) Bridge](references/tla-bridge.md) |
| Iterative `init` -> `record` -> `lock` -> `status` -> `verify` -> `solve` -> `verify --on` -> `diff` loop and multi-owner model assembly | [Common Loop and Model Assembly](references/common-loop.md) |

## 3. Layer Boundaries and Non-Negotiable Rules

Respect what belongs in each layer:

| Layer | Put Here | Never Put Here |
| --- | --- | --- |
| **Schema / Atom Definitions** (`*.atoms`) | Code-independent vocabulary, types, `StringLit` descriptions, ownership, alignments | Observed values, verdicts, hand-written SHA-256 hashes, conclusion identifiers |
| **Design Rules / Law** (`*.law`) | The 7 primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) | Hard-coded snapshot measurements, result handles, internal solver matrices |
| **Observations / ArchMap** (`*.archmap`) | Primitive facts with 1-based line anchors (`@ "rel/path:L1-L2"`), mode, and acquisition method; `candidate`, `interpretation`, `trace` | Conclusion identifiers (`is_violation`, etc.), confirmation costs, SHA-256, byte offsets, test code |
| **Reproducibility Lock** (`archsig.lock`) | CLI-managed schema digest, file SHA-256, resolved `byte_span`, excerpt digest | Manual edits, silent overwrites of drifted anchors |
| **Compute Engine** (`archsig` binary) | Unified IR construction, automatic backend selection & re-evaluation, typed `handle`s, `archsig.response/1` & `evidence.json` | Unconditional code-fidelity claims, silent completion of `missing` with `0`/`false`/`[]`/`none` |
| **Restoration & Re-Verification** (SKILL + human) | Applying chosen repair candidates to real code, recording a new snapshot (`record`/`diff`), running tests | Treating model re-evaluation (`exact_algebraic_model`) as proof of real-code correctness |

Strict rules:

- **Separate fact mode from acquisition method**: Never conflate `Origin` mode (`observed`/`proposed`/`specification`) with method (`static_analysis`/`runtime_observation`/`llm_candidate`/`human_adopted`). Any value read directly from source without actually running a static analyzer—even a simple constant—must use `via llm_candidate`, never `via static_analysis` or unconfirmed `via human_adopted`. Keep unverified conflicting values in `candidate`.
- **Preserve missing values and candidate spaces**: Never replace `missing` or omitted fields with `0`/`false`/`[]`/`none`. Never mix `required` target laws into unobserved candidates.
- **Keep multiple interpretations and solutions**: Never collapse multiple consistent interpretations or minimal sets to a single point. Treat an empty fiber (0 consistent branches) as `undetermined` (`empty_interpretation_fiber`), not `established`.
- **No conclusion injection**: Never place forbidden identifiers (`is_violation`, `residual_ideal`, `obstruction`, etc.) in `.atoms` or `.archmap` (exit `65`). Never put a `fix`ed field in `allow`.
- **Exclude test code**: Never mix test code or temporary test logs into `observed` facts.

## 4. Standard Workflow

### Step 1: Frame the Request in 4 Parts and Prepare the Workspace

Structure the task into four items:

1. **Current implementation**: Operations, shared state, and structure to observe at a fixed revision.
2. **Design rules to preserve**: Invariants to hold across changes (`required` laws should trace to specs or human adoption).
3. **Permitted changes**: Fields/parameters allowed to change (lock everything else with `fix`).
4. **Target condition**: Desired `goal`, staged migration, concurrent merge, or diagnostic question.

Use `archsig init` for a new workspace, or `archsig status` and `archsig fmt --check` for an existing one.

```sh
"$cli" init --name ServiceAudit --root /path/to/repo --dir "$work/ws"
```

### Step 2: Observe Usage Context and Build Unified DSL Inputs

- Record facts actually produced by static analyzers (type checkers, linters, compilers) as `via static_analysis`, direct LLM source readings as `via llm_candidate`, and specification rules as `specification via human_adopted` (see [Static Analysis Intake and Conflict Triage](references/static-analysis-intake.md)).
- Prefer `archsig record` over hand-editing `.archmap`. `record` performs immediate type checking and atomic `.archmap` / `archsig.lock` updates under an exclusive lock.

```sh
"$cli" record --workspace "$work/ws/archsig.workspace" \
  --map maps/service.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis \
  --at src/service.rs:10-28 \
  --subject svc_main:Service --set enabled=true --set limit_cap=100
```

### Step 3: Check Formatting, Lock Freshness, Compute, and Chain Handles

Every command outputs deterministic single-line JSON (`archsig.response/1`) on `stdout` by default; add `-H` / `--human` for readable summaries. Inspect large proof artifacts via `.archsig/evidence/<handle>.json`, `--full-evidence`, or `archsig show <handle> --evidence`.

```sh
# 1. Check formatting, syntax, types, and freshness
"$cli" fmt --workspace "$work/ws/archsig.workspace" --check
"$cli" status --workspace "$work/ws/archsig.workspace" --freshness

# 2. Verify invariants (-H for human-readable output)
"$cli" verify --workspace "$work/ws/archsig.workspace" --snapshot v1 -H

# 3. Search for repair candidates and independently re-verify a candidate handle
"$cli" solve --workspace "$work/ws/archsig.workspace" --change Rules.adjust --snapshot v1
"$cli" verify --workspace "$work/ws/archsig.workspace" --on h_sol_XXXXXX#0
```

Follow [CLI Workflow](references/cli-workflow.md) for the 10 exit codes, 26 `UndeterminedCode` values, 50 SHIGURE limits (`--limit KEY=N`), `--timeout`, and `--jobs`.

### Step 4: Interpret Results, Apply Changes, and Re-Observe

- **Always read `next_actions[]` and `proof_scope`**: On `exit_code == 2` (`undetermined`), follow `missing_slots[]` and `next_actions[]` (e.g., `plan-obs --from <h>`, `tla export`). Do not confuse `proof_scope.bounded == true` (bounded model check) with an unbounded proof.
- **Check freshness and diff after code edits**: Run `archsig status --freshness` and `archsig diff --impact`. Use `archsig lock --relocate` when only line numbers shifted, or `archsig lock --rehash` after confirming intentional code changes (`archsig lock` alone stops safely without overwriting drifted anchors). Record the updated state as `v2 extends v1` and compare with `archsig diff v1 v2`.

```sh
"$cli" status --workspace "$work/ws/archsig.workspace" --freshness
"$cli" diff --workspace "$work/ws/archsig.workspace" --impact
"$cli" diff --workspace "$work/ws/archsig.workspace" v1 v2
```

## 5. Known Boundaries and the 4 Human Decision Gates

### Applicability Boundaries (v0.6.0)

These cases return `undetermined` (exit `2`) with a reason code instead of approximating:

- Linear inequality repair over `Z` (`integer_inequality_out_of_scope`)
- General nonlinear point existence over `Q` / `Z` (`nonlinear_point_existence_out_of_scope`)
- `verify --all-words` on `operation`s with `when` guards (`guarded_operation_requires_model_check` -> suggests `tla export`)
- Unbounded migration search without `max_steps` / `max_length` (`unbounded_search_out_of_scope`)
- Exceeding any of the 50 SHIGURE resource limits (`resource_limit_exceeded` -> tunable via `--limit KEY=N`)

### 4 Human Decision Gates (`HumanGate`)

Pause and ask the user at these four gates:

1. **`adopt_required_law`**: Whether to adopt an observed convention or hypothesis as a `required invariant`.
2. **`confirm_observation`**: Whether to confirm a `via llm_candidate` reading or resolve conflicting candidates as fact.
3. **`review_constraints_or_scope`**: Which constraints or permitted change scope to relax when `refuted` or at a resource limit.
4. **`choose_among_solutions`**: Which valid repair candidate (`h#0, h#1, ...`), minimal scope, or observation plan to select.

## 6. Bundled Unified DSL Assets and Verification Script

The assets below are minimal synthetic examples for verifying CLI syntax and behavior (not real project observations). Run [verify-assets.sh](scripts/verify-assets.sh) in an isolated temp directory to verify all 9 use cases and negative cases:

```sh
sh "$skill/scripts/verify-assets.sh" "$cli" "$work/verify-assets"
```

- **UC-1 Basic rule verification and `record`/`lock`**: [uc1-basic-rules](assets/uc1-basic-rules/archsig.workspace) ([billing.atoms](assets/uc1-basic-rules/schemas/billing.atoms) / [billing.law](assets/uc1-basic-rules/laws/billing.law) / [billing.archmap](assets/uc1-basic-rules/maps/billing.archmap))
- **UC-2 Missing slots, partial evaluation, all-words safety, closed-scope infeasibility**: [uc2-partial-safety-closed](assets/uc2-partial-safety-closed/archsig.workspace)
- **UC-3 Repair search, `verify --on`, optimization, future requirements**: [uc3-solve-optimize-future](assets/uc3-solve-optimize-future/archsig.workspace)
- **UC-4 Freshness relocation, `diff --impact`, snapshot diff, internal replacement**: [uc4-freshness-diff-replace](assets/uc4-freshness-diff-replace/archsig.workspace)
- **UC-5 Conflict triage, candidate removal, before/after comparison**: [uc5-triage-conflicts](assets/uc5-triage-conflicts/archsig.workspace)
- **UC-6 Multi-owner assembly, concurrent merge, visibility completion, staged migration**: [uc6-compose-migrate](assets/uc6-compose-migrate/archsig.workspace)
- **UC-7 Polyglot anchor invariance and alias analysis**: [uc7-multilang-aliases](assets/uc7-multilang-aliases/archsig.workspace)
- **UC-8 Guarded transitions TLA+ export and counterexample/pass log ingestion**: [uc8-tla-bridge](assets/uc8-tla-bridge/archsig.workspace)
- **UC-9 Adaptive observation planning, empty fiber `undetermined`, minimal linear realization, integer obstructions**: [uc9-plan-obs-trace-int](assets/uc9-plan-obs-trace-int/archsig.workspace)
- **Required negatives (JSON rejection, legacy syntax rejection, conclusion injection rejection)**: [invalid-json-input.atoms](assets/negatives/invalid-json-input.atoms) / [legacy-invalid.law](assets/negatives/legacy-invalid.law) / [conclusion-injection.atoms](assets/negatives/conclusion-injection.atoms)
