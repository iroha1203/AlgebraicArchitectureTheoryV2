---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Troubleshooting — ArchSig v0.6.1"
heading: "Troubleshooting, Boundaries & Glossary"
eyebrow: "DOCS // TROUBLESHOOTING"
description: "Complete diagnostic reference for ArchSig v0.6.1: all 26 UndeterminedCode reasons, 5 non-confusion rules, all 50 SHIGURE limits, common CLI diagnostics, 7 production scaling habits, release checksums, and EN/JA glossary."
order: 216
llmsLabel: "ArchSig Docs: Troubleshooting & Limits (EN)"
---

> **What you will learn**: Use this page whenever ArchSig returns `undetermined` (exit `2`), hits a solver limit, or reports a CLI/DSL error. It lists all 26 `UndeterminedCode`s with concrete fixes, all 50 `--limit` keys, common error recipes, 7 production scaling habits, release archive checksum verification, and an EN/JA glossary.

## 1. All 26 Undetermined Reason Codes (`UndeterminedCode`, exit `2`)

An `undetermined` verdict (exit `2`) is not a crash—it means ArchSig stopped honestly because facts are missing or the problem crosses an explicit solver boundary. Look up the exact `code` below:

| Code | What Happened & What to Do |
| --- | --- |
| `unobserved_dependency` | A field is `missing`, a `complete` record is missing, or a trace is too short. Check `missing_slots[]` or run `plan-obs --from <h>`, then add the facts with `archsig record`. |
| `guarded_operation_requires_model_check` | `verify --all-words` hit a `when`-guarded `operation` or branch depending on numeric/non-finite state. Switch to `archsig tla export` -> `tla ingest` (purely finite-control `Bool`/enum guards are decided directly by `--all-words`). |
| `nonlinear_point_existence_out_of_scope` | Nonlinear polynomial rational/integer point existence over `Q`/`Z` fell outside prime-power refutation and Hensel–Newton simple-root lifting. Linearize, bound finitely, or review constraints. |
| `integer_inequality_out_of_scope` | Linear inequality repair over `Z`. Model over `Fp(p)`/`Q`, discretize finite candidates, or review constraints. |
| `rational_change_quantification` | An unexpandable quantifier appeared inside a rational halfspace repair. Bound finite domains explicitly. |
| `infinite_presentation_not_finitely_reducible` | The constraint presentation is infinite and cannot be reduced finitely. |
| `unsupported_coeff_ring` | The command does not support the inferred coefficient ring (for example, non-field `Z` in `--closed-scope` or a 3-PR merge). |
| `quotient_ideal_out_of_scope` | Parametric quotient ideal membership over `Z` is out of scope (0-parameter `Z` quotients are decided via strong Gröbner bases). |
| `open_condition_in_interaction` | A non-zero condition (`!= 0`, `D(g)`) interacts essentially with minimal conflict (MUS) analysis. |
| `unbounded_search_out_of_scope` | Search has no step limit. Set `max_steps` in `migration` or pass `--max-steps N`. |
| `constructible_stratification_out_of_scope` | Solution-space shape or dimension is outside automatic stratification. |
| `finite_enumeration_out_of_scope` | The candidate space is structurally non-finite and cannot be enumerated. |
| `universal_ring_out_of_scope` | Checking stability across all numeric domains at once is out of scope. |
| `non_noetherian_infinite_presentation` | An infinite structure that cannot be described finitely blocks local comparison. |
| `square_zero_condition_violated` | The first-order approximation prerequisite (`M^2 = 0`) does not hold. |
| `syzygy_out_of_scope` | Lifting dependencies over an unverified integer family is out of scope. |
| `artin_order_out_of_scope` | Local expansion order is too small or a linear hypothesis is missing. |
| `diagnostics_stratification_out_of_scope` | Diagnostic stratification is out of scope (for example, an unsupported `Z` base). |
| `disconnected_graph_out_of_scope` | The target graph is disconnected or not a simple graph. |
| `unsupported_completion_class` | The missing-value completion class is neither a finite table nor affine. |
| `operator_not_uniquely_determined` | The transition operator is not uniquely determined across revisions. |
| `operator_revision_reuse_rejected` | Operator changes prevent SNF reuse. Re-run without `--snf-reuse`. |
| `empty_interpretation_fiber` | Zero interpretation branches match the observed snapshot (`proof_scope.vacuously_true_empty_fiber: true`). Check for conflicting assumptions or observations. |
| `visibility_insufficient` | The fields exposed by `expose` are not enough to decide the invariant. Run `archsig compose --visibility` to find the minimal extra fields to expose. |
| `resource_limit_exceeded` | One of the 50 SHIGURE limits below was hit (for example, pass `--limit max_enum_points=512` when universally checking >=257 subjects). |
| `applicability_condition_not_met` | Another explicit mathematical prerequisite was not met (see `findings[].detail`). |

## 2. Five Non-Confusion Rules

1. **Unobserved (`missing`) != `0` / `false` / `[]` / `none`**
2. **Complex/algebraic solution != existence of a `Q` or `Z` point**
3. **Multiple valid solutions (`>= 2` candidates) != no solution (`refuted`)**
4. **Empty interpretation fiber (`0` matching branches) != universally established**
5. **Model re-evaluation (`exact_algebraic_model` / `bounded_model_check`) != proof of unmodeled source behavior**

## 3. All 50 SHIGURE Calculation Limits (`--limit KEY=N`)

Override any limit with `limit KEY = N;` in `archsig.workspace` or repeatable `--limit KEY=N` CLI flags:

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

## 4. Common Errors & Diagnostic Recipes

- **`missing_inputs` (exit `65`)**: `archsig init` starts with an empty `archsig.workspace` (`schemas []; laws []; maps [];`). Create your initial `.atoms`, `.law`, and `.archmap` files and register them in `archsig.workspace` (or pass `--schema` / `--law` / `--map`) before running `record` or compute commands.
- **`conflicting_flags` (exit `64`)**: You combined flags from incompatible modes (such as `--max-violations` with `--all-violations`, `--why-not` with `--diagnose`/`--optimize`, or `--expose` without `--closed-scope`/`--aliases`). Run `archsig <COMMAND> --help` to see valid combinations.
- **`subject_type_mismatch` (exit `65`)**: A subject ID was recorded with a different entity type than its existing entry in the same snapshot or parent `extends` chain. Keep the original entity type or choose a new subject ID.
- **`conclusion_injection` (exit `65`)**: Remove forbidden verdict/diagnostic names (`is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal`, etc.) from `.atoms`/`.archmap` (domain names like `is_valid` are fine, and `.law` is unaffected), and never edit a `fix`ed field inside `allow`.
- **`lock_stale` (exit `65`) / `archsig lock` exit `1`**: Run `archsig status --freshness` and `archsig diff --impact` to inspect what changed. Use `archsig lock --relocate` for pure line shifts. For `stale_content`, inspect the lines—record `v2 extends v1` if behavior changed, or run `archsig lock --rehash --anchor "rel/path:L1-L2"` only after confirming behavior stayed the same.
- **`ambiguous_default_snapshot` (exit `64`)**: Pass `--snapshot <ID>` on the command line or set `default_snapshot <ID>;` in `archsig.workspace`.
- **`stale_handle` (exit `65`)**: Input DSL files changed after that handle was created. Re-run the command instead of reusing the old handle.
- **`why_not_*` (`solve --why-not` exit `1`)**: Lists every violated constraint without stopping early: `why_not_fix_violated`, `why_not_allow_out_of_scope` (`detail.pinned_unspecified_slots` shows coupled baseline-pinned slots when relevant), `why_not_goal_violated`, and `why_not_invariant_violated`.
- **`tower_lim1_obstruction` (`compose --migrate` exit `1` / `solve --diagnose`)**: Every finite prefix is solvable, yet non-unimodular backward transitions block a consistent global extension across the chain. Review transition factors or boundary compensation rules.
- **`guarded_op_domain_conflict` / `normalization_section_missing` / `normalization_info_loss` (`triage --aliases`)**: Alias pairs with diverging `when`-guards or successor observations are rejected (`refuted`). Valid quotients that lack a fixed commuting representative (`normalization_section_missing`) or keep nontrivial endpoint automorphism kernels (`|K_Y| > 1`, `normalization_info_loss`) emit structured normalization diagnostics.
- **`symmetry_lift_h2_obstruction` (`compose --merge` / `--assemble` / `--migrate` exit `1`)**: Individual failover or symmetry steps work locally, but composing them in a round trip hits a holonomy/`H^2` cocycle obstruction (`failing_word` in `evidence.json` under `holonomy_h2`). Review edge transitions or fiber compensation maps.
- **`modular_domain_expansion_leak` (`compose --compare-reading --coeff-target` exit `1`)**: Quantizing linear `when`-guards to `Fp(p)` made mutually exclusive operations overlap on new concrete inputs (`detail.leaked_witness_vectors`) or broke unique output assignment (`value_map_descends: false`).
- **`derived_intersection_tor1_nonzero` (`solve --diagnose` warning)**: A common solution exists, but multiple `invariant` groups overlap redundantly (`detail.witness_polys`, `evidence.json` `derived_tor1`), making the design fragile under small spec edits.
- **`spectral_mode_mismatch` / `spectral_monodromy_obstruction` (`compose --compare-reading` exit `1` / `plan-obs --interpretation` warning)**: Coarse and fine linear transition operators have incompatible frame-invariant eigenmodes (`spectral_mode_mismatch`), or branches varying with a scalar parameter swap eigenvalues so no single global mode can be selected (`spectral_monodromy_obstruction`).
- **`duplicate_field_assignment` / `cross_origin_overwrite_blocked` (exit `65`)**: Duplicate field assignments inside the same `subject`/`update` block, or conflicting `llm_candidate` overwrites on a `static_analysis`/`human_adopted` definite slot in the same snapshot, are rejected fail-closed. Prefer `archsig record` over hand-editing `.archmap`, record disagreements with `--candidate`, and resolve via `archsig triage` (or `triage --compare` -> `record --adopt` across observer snapshots) or record a new snapshot with `--extends`.
- **`goal_references_pre_state_of_allowed_slot` / `out_of_scope_subject_violations` (`solve` exit `1`)**: Leaving an `allow`-targeted field unprimed (`x.f`) inside `goal`/`invertible` constrains the pre-change state; always prime post-change targets as `x.f'`. When multiple subjects simultaneously violate an invariant under a single-subject `change`, use `solve --each-violating` for independent multi-subject repair or follow the emitted per-subject `--bind p=@snap/subj` commands in `next_actions[]`.
- **IR subgraph DAG cache (`.archsig/cache/subgraph/`)**: Reuses verified per-patch summaries after localized edits while keeping `stdout` and `evidence.json` byte-for-byte identical to `--no-cache`.

## 5. Production Modeling & Scaling Quick Guide

Use this checklist when scaling ArchSig from a small prototype to a multi-hundred-file production repository:

| Goal | Recommended Practice | Primary Flag / Construct |
| --- | --- | --- |
| Exact file/line locations in reports | Model one `subject` per file, service, or component rather than merging unrelated files under one anchor. | `subject x: T by o_file` |
| Prevent PR diff fan-out | Anchor the snapshot base origin (`o_base`) to a low-churn manifest (`Cargo.toml`, `package.json`, etc.) and pipe unified diffs at hunk precision. | `git diff -U0 \| archsig diff --impact --changed-diff -` |
| Scale nested `forall` rules | Lift outer quantifiers into invariant parameters (e.g., `invariant check(s: System, m: Owned<Module, s>)`) so budgets reset per tuple and parallelize deterministically. | `--jobs N` |
| Verify 257+ subjects cleanly | Raise `max_enum_points` (default `256`) alongside parallel workers, or persist it in `archsig.workspace`. | `--limit max_enum_points=4096 --jobs 4` |
| Separate CI blockers from advisories | Split rules across purpose-specific `law` modules and mark mandatory gates `required` vs. recommended checks `optional`. | `--law-module`, `verify --include-optional` |
| Guard deterministic facts & converge drift | Record extractor output as `static_analysis` (activating `cross_origin_overwrite_blocked`), isolate AI readings as `llm_candidate`, compare observers, and promote confirmed picks. | `triage --compare` → `record --adopt` |
| Choose full vs. incremental `verify` | Run full `verify` on small scalar workspaces; use `verify --from-diff` and `plan-obs --test-cases --from-diff` for heavy quantified models, QA compression, and `unmodeled_changed_path` isolation. | `verify --from-diff`, `--test-cases --from-diff` |

## 6. Release Archives & Checksum Verification

ArchSig `v0.6.1` publishes four prebuilt platform archives plus `SHA256SUMS.txt` on GitHub Releases:

- `archsig-v0.6.1-linux-x86_64.tar.gz` (Linux x86_64)
- `archsig-v0.6.1-linux-arm64.tar.gz` (Linux arm64)
- `archsig-v0.6.1-macos-arm64.tar.gz` (macOS Apple Silicon; on Intel x86_64 macOS, build from source with `cargo build --release` under `tools/archsig/`)
- `archsig-v0.6.1-windows-x86_64.zip` (Windows x86_64)

Verify any downloaded archive against `SHA256SUMS.txt` before extracting:

```sh
# Linux
sha256sum -c SHA256SUMS.txt --ignore-missing

# macOS (Apple Silicon)
shasum -a 256 -c SHA256SUMS.txt --ignore-missing
```

## 7. EN / JA Quick Glossary

| English | Japanese | Role |
| --- | --- | --- |
| AAT (Algebraic Architecture Theory) | AAT（代数的アーキテクチャ論） | Mathematical theory constructing architecture geometry from Atoms and Laws |
| SHIGURE | SHIGURE | The latest edition of AAT incorporating schemes and stacks |
| SHIGURE engine | SHIGURE エンジン | The Rust implementation of SHIGURE |
| ArchSig | ArchSig | The CLI tool powered by the SHIGURE engine |
| Schema (`*.atoms`) | スキーマ / Atom 定義 | Shared types, meanings, ownership, alignments |
| Law (`*.law`) | 設計ルール / Law | 7-primitive architecture specification |
| ArchMap (`*.archmap`) | 観測データ / ArchMap | Source-anchored observations, candidates, interpretations, traces recorded from external observers |
| `established` / `refuted` / `undetermined` | 成立 / 反証 / 判定不能 | Primary three-valued verdicts |
| `Origin.mode` | 事実の区分 | `observed` / `proposed` / `specification` |
| `Origin.kind` | 取得手段 | `static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted` |
