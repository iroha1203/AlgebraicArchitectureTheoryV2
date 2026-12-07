# ArchSig v0.6.0 CLI Workflow

## Contents

1. [All 15 CLI Commands](#1-all-15-cli-commands)
2. [Common Global Flags](#2-common-global-flags)
3. [Response Envelope (`archsig.response/1`), Handles, and Evidence](#3-response-envelope-archsigresponse1-handles-and-evidence)
4. [Exit Codes (All 10)](#4-exit-codes-all-10)
5. [26 Undetermined Reason Codes (`UndeterminedCode`)](#5-26-undetermined-reason-codes-undeterminedcode)
6. [50 SHIGURE Resource Limits](#6-50-shigure-resource-limits)

---

## 1. All 15 CLI Commands

Every option accepts both `--flag value` and `--flag=value`. Unknown flags or missing required flags return `usage` (exit `64`).

| Category | Command | Purpose and Key Syntax |
| --- | --- | --- |
| Setup & Maintenance | `init` | Initialize workspace: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| Setup & Maintenance | `fmt` | Canonical Unified DSL formatting/checking: `archsig fmt [--check] [PATHS...]` |
| Setup & Maintenance | `lock` | Manage `archsig.lock` (stops safely on anchor drift): `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| Setup & Maintenance | `record` | Atomically update `.archmap` and `archsig.lock` under `.archsig/write.lock` (single item or `--batch <FILE\|->` JSON/JSONL, with `--origin` reuse and idempotent `--subject` merge): `archsig record [--map PATH] (--batch <FILE\|-> \| --origin ID [--mode M --via K] [--at path:L1-L2] [--note TEXT] (--snapshot ID [--extends ID] (--subject ID:TypeRef --set K=V ... \| --candidate [--alias A==B] \| --remove KIND TARGET [--origin ID]) \| --interpretation ID --on SNAP --branch ID ... \| --trace ID --on TypeRef[,...] --observing TypeExpr --entry ...))` |
| Setup & Maintenance | `status` | Static validation, declarations, missing slots, and freshness check: `archsig status [--freshness]` |
| Core Compute | `verify` | Rule verification, view evaluation, partial evaluation, all-words safety, closed-scope infeasibility: `archsig verify [--snapshot ID] [--target DECL]... [--eval VIEW \| --on HANDLE \| --all-words [--entity E] [--param-val K=V] [--dual-probe] \| --closed-scope --expose E... --change C] [--bind P=@snap/subj]` |
| Core Compute | `solve` | Repair search, minimal scopes, Pareto optimization, obstruction diagnosis, future-requirement resilience: `archsig solve --change DECL [--snapshot ID] [--target DECL]... [--bind ...] [--diagnose] [--optimize scope,cost] [--future-req DECL [--req-dir K=V] [--compare-law LAW]] [--rational-relax] [--max-candidates N]` |
| Core Compute | `compose` | Multi-owner assembly, PR merge, visibility completion, internal replacement, staged migration, reading comparison: `archsig compose (--assemble \| --merge H... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading) ...` |
| Core Compute | `triage` | Multi-source conflict triage and contextual alias equivalence analysis: `archsig triage [--snapshot ID] [--target DECL]... [--aliases [--correspondence C] [--expose E] [--context-closed]]` |
| Core Compute | `plan-obs` | Missing-slot tracking, multi-interpretation adaptive plans, minimal linear realization, fiber sufficiency: `archsig plan-obs (--from H \| --interpretation ID [--change C] [--adaptive] \| --from-trace ID [--max-state-dim N] [--compare ID] [--check-minimality] \| --check-fibers --expose E... --target T) ...` |
| Core Compute | `diff` | Source change impact (`--impact`) and snapshot/candidate diffing: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on HANDLE]) [--target DECL]... [--snf-reuse]` |
| Inspect & Bridge | `show` | Inspect saved handle, candidate assignments, and evidence: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| Inspect & Bridge | `tla` (`export` / `ingest`) | Export Unified IR to TLA+/`.cfg`/`tla-mapping.json` and ingest TLC logs (also reads logs/mappings under workspace dir when separate from `workspace.root`): `archsig tla export --law-module MOD --out DIR [--snapshot S \| --on H] [--bound V=A..B] [--param P=A..B] [--check-deadlock true\|false \| --no-check-deadlock]` (deadlock checking defaults to `true`) / `archsig tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot S] [--record-entity E] [--record-subject ID]` |
| Info | `version` | Return version, envelope format, and semantics (`archsig/0.6.0`): `archsig version` |
| Info | `help` | Return summary of all 15 commands and global flags: `archsig help [COMMAND]` |

---

## 2. Common Global Flags

Global flags may appear anywhere on the command line (parsed ahead of subcommand args in `crates/cli/src/args.rs`).

| Flag | Description | Default |
| --- | --- | --- |
| `--workspace PATH` | Path to `archsig.workspace` | `./archsig.workspace` |
| `--root PATH` | Override source repository root | `workspace.root` |
| `--schema PATH` | `.atoms` file(s) (repeatable or comma-separated) | `workspace.schemas` |
| `--law PATH` | `.law` file(s) (repeatable or comma-separated) | `workspace.laws` |
| `--map PATH` | `.archmap` file(s) (repeatable or comma-separated) | `workspace.maps` |
| `--locked` | Forbid updating `archsig.lock`; fail with exit `65` on any freshness mismatch | Off |
| `--no-root` | Skip source-file freshness checks (`source_freshness: "unchecked"`) | Off |
| `--no-cache` | Ignore `.archsig/cache/` and recompute everything | Off |
| `-H`, `--human` | Human-readable summary (alias for `--format human`) | `--format json` |
| `--format json\|pretty\|human` | Output format on `stdout` (default is deterministic single-line JSON) | `json` |
| `--full-evidence` | Expand full evidence inline on `stdout` | Off |
| `--limit KEY=N` | Override any of the 50 SHIGURE resource limits with a positive integer (repeatable) | `workspace` / defaults |
| `--timeout DURATION` | Cooperative timeout (`500ms`, `30s`, `2m`, `1h`) | Unlimited |
| `--jobs N` | Deterministic parallel workers (byte-identical output to `N=1`) | `1` |
| `--max-file-bytes N` | Max bytes per input file | `67108864` (64 MiB) |
| `--out DIR` | Write `response.json` + `evidence.json` (or TLA+ files) to `DIR` | `.archsig/` only |
| `--overwrite` | Allow overwriting an existing `--out DIR` (symlinks are always rejected) | Off |
| `--create-parents` | Create missing parent directories for `--out DIR` | Off |
| `--no-fsync` | Skip `fsync` on writes (for tests/temp dirs) | Off |
| `--verbose` / `--progress` | Emit progress and selected backend info to `stderr` | Off |

---

## 3. Response Envelope (`archsig.response/1`), Handles, and Evidence

Every command emits a single `archsig.response/1` JSON envelope on `stdout` (`semantics: "archsig/0.6.0"`).

- **`verdict` (8 values)**: `"established"`, `"refuted"`, `"undetermined"`, `"usage"`, `"invalid"`, `"unsupported"`, `"error"`, `"interrupted"`.
- **Null rules for handles**: Non-compute commands (`init`, `fmt`, `lock`, `record`, `status`, `show`, `version`, `help`) and pre-compute errors (`usage`, `invalid`, `unsupported`, `error`) set `handle`, `evidence_ref`, and `proof_scope` to `null`. Compute commands (`verify`, `solve`, `compose`, `triage`, `plan-obs`, `diff`, `tla export`, `tla ingest`) persist results in `.archsig/store/<handle>.json` and `.archsig/evidence/<handle>.json` and return a typed `handle` (e.g., `h_sol_7f3a`).
- **Candidate indexing and handle chaining**: Handles with `candidates[]` can be indexed as `h_sol_7f3a#0` and chained into `verify --on h#0`, `compose --merge h1#0 h2#0`, `diff v1 --on h#0`, `tla export --on h#0`, and `plan-obs --from h`. Using a handle after input files change fails with `stale_handle`.
- **`findings[]` kinds (11 values)**: `violation`, `counterexample`, `obstruction`, `conflict`, `missing`, `candidate_solution`, `migration_step`, `visibility_gap`, `regression`, `realization`, `undetermined_reason`. When `--root` is active, anchored items include 1-based `locations[].{path, line_start, line_end, origin_id, origin_mode, origin_kind}`.
- **`next_actions[]`**: `"run_command"`, `"record_observation"`, `"run_tla"`, `"adjust_limit"`, `"ask_human"` (4 gates: `adopt_required_law`, `confirm_observation`, `review_constraints_or_scope`, `choose_among_solutions`).
- **`proof_scope`**: `scope_kind` (`exact_algebraic_model` / `bounded_model_check` / `partial_evaluation`), `backends_used`, `source_freshness` (`fresh` / `stale` / `unchecked`), `applicability_satisfied`, `bounded`, `vacuously_true_empty_fiber`, `reevaluation_verified`, `caveat`.

---

## 4. Exit Codes (All 10)

| Exit Code | `verdict` | Meaning |
| ---: | --- | --- |
| `0` | `established` | All checks passed, feasible solutions found, or setup/info command succeeded |
| `1` | `refuted` | Rule violation, counterexample, conflict, no solution, anchor drift, or `fmt --check` diff |
| `2` | `undetermined` | Missing observation, empty fiber, out-of-scope input, or resource limit exceeded (valid output) |
| `64` | `usage` | Invalid CLI arguments/flags or ambiguous default snapshot |
| `65` | `invalid` | DSL syntax/type/reference/conclusion-injection error, or `--locked` freshness mismatch |
| `69` | `unsupported` | Unsupported external format or requested feature |
| `70` | `error` | I/O failure, write-lock contention, or internal error |
| `124` | `interrupted` | `--timeout` exceeded (`interrupt_kind: "timeout"`) |
| `130` | `interrupted` | Cooperative `SIGINT` (`interrupt_kind: "SIGINT"`) |
| `143` | `interrupted` | Cooperative `SIGTERM` (`interrupt_kind: "SIGTERM"`) |

(POSIX `141` `BrokenPipe` is returned only when the stdout pipe closes.)

---

## 5. 26 Undetermined Reason Codes (`UndeterminedCode`)

Exact codes returned in `findings[].code` when `verdict == "undetermined"` (exit `2`):

1. `unobserved_dependency` — depends on `missing` slots or insufficient word length (`missing_slots[]` populated)
2. `guarded_operation_requires_model_check` — `--all-words` requested on a `when`-guarded `operation` (suggests `tla export`)
3. `nonlinear_point_existence_out_of_scope` — general nonlinear polynomial point existence over `Q` / `Z`
4. `integer_inequality_out_of_scope` — linear inequality repair over `Z`
5. `rational_change_quantification` — infinite quantification outside the rational half-space kernel
6. `infinite_presentation_not_finitely_reducible` — infinite presentation without finite reduction
7. `unsupported_coeff_ring` — coefficient ring unsupported by the requested operation (e.g., non-field `open_repair` / 3-way PR merge, non-principal `Z` cofactor)
8. `quotient_ideal_out_of_scope` — parametric quotient-ring membership over `Z`
9. `open_condition_in_interaction` — minimal inconsistency analysis involving essential open condition $D(g)$
10. `unbounded_search_out_of_scope` — unbounded search missing `max_steps` / `max_length`
11. `constructible_stratification_out_of_scope` — constructible image / stratification outside supported dimension/structure
12. `finite_enumeration_out_of_scope` — structurally non-finite candidate space
13. `universal_ring_out_of_scope` — outside universal coefficient-ring stability scope
14. `non_noetherian_infinite_presentation` — non-Noetherian infinite presentation blocking Artin local isomorphism check
15. `square_zero_condition_violated` — square-zero extension condition $M^2 = 0$ not met
16. `syzygy_out_of_scope` — syzygy computation out of scope (e.g., unverified `Z` family)
17. `artin_order_out_of_scope` — insufficient Artin order or unmet linearity assumption
18. `diagnostics_stratification_out_of_scope` — diagnostics stratification out of scope
19. `disconnected_graph_out_of_scope` — disconnected or non-simple graph
20. `unsupported_completion_class` — completion expression neither finite-table nor affine
21. `operator_not_uniquely_determined` — operator not uniquely determined across revision
22. `operator_revision_reuse_rejected` — operator change violates SNF reuse conditions
23. `empty_interpretation_fiber` — 0 interpretation branches consistent with observations (`proof_scope.vacuously_true_empty_fiber: true`)
24. `visibility_insufficient` — `expose` reads do not factor the target Law verdict
25. `resource_limit_exceeded` — one of the 50 SHIGURE resource limits below was exceeded
26. `applicability_condition_not_met` — another explicit applicability precondition was not satisfied

---

## 6. 50 SHIGURE Resource Limits

Configured via `--limit KEY=N` or `limit KEY = N;` in `archsig.workspace`. All values must be positive integers (defaults defined in `crates/common/src/shigure_limits.rs`).

| Key | Default | Key | Default |
| --- | ---: | --- | ---: |
| `max_buchberger_pairs` | `4096` | `max_syzygy_pairs` | `4096` |
| `max_fp_points` | `65536` | `max_artin_dim` | `256` |
| `max_constructible_strata` | `128` | `max_image_branches` | `64` |
| `max_image_y_pairs` | `256` | `max_quotient_branches` | `64` |
| `max_quotient_y_pairs` | `256` | `max_congruence_steps` | `10000` |
| `max_hitting_set_steps` | `50000` | `max_hitting_set_results` | `4096` |
| `max_set_partitions` | `4096` | `max_completions` | `4096` |
| `max_revision_completions` | `4096` | `max_obs_realizations` | `256` |
| `max_obs_candidates` | `256` | `max_obs_indices` | `16` |
| `max_subset_steps` | `65536` | `max_support_completions` | `4096` |
| `max_combined_strata` | `128` | `max_word_lift_skeletons` | `256` |
| `max_lift_basis_terms` | `28` | `max_dim_realization_vertices` | `16` |
| `max_diagnostic_partitions` | `128` | `max_enum_points` | `256` |
| `max_rational_root_coeff` | `1000000000` | `max_rational_root_divisors` | `4096` |
| `max_path_candidates` | `512` | `max_affine_mus_records` | `16` |
| `max_mus_records` | `14` | `max_bigint_bits` | `16384` |
| `max_poly_terms` | `16384` | `max_adaptive_states` | `65536` |
| `max_pareto_scopes` | `256` | `max_migration_vertices` | `16` |
| `max_migration_states` | `1024` | `max_treewidth_bag_tuples` | `65536` |
| `max_visibility_candidates` | `16` | `max_visibility_table_rows` | `1024` |
| `max_safe_scheme_word_length` | `16` | `max_safe_scheme_generators` | `128` |
| `max_fitting_minors` | `1024` | `max_nonabelian_group_search` | `65536` |
| `max_open_repair_cells` | `256` | `max_open_repair_scopes` | `64` |
| `max_hankel_words` | `512` | `max_hankel_dim` | `64` |
| `max_int_obs_dim` | `32` | `max_prime_factor_steps` | `65536` |

Example: to verify 300+ subjects at once, pass `--limit max_enum_points=512` (or set `limit max_enum_points = 512;` in `archsig.workspace`).
