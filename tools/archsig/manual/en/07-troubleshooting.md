# Chapter 7: Troubleshooting, Boundaries & Glossary

[<- Chapter 6: CLI Command Reference](06-cli-and-queries.md) | [Back to Contents](README.md)

## 1. All 26 Undetermined Reason Codes (`UndeterminedCode`, exit `2`)

An `undetermined` verdict (exit `2`) is a valid, non-error mathematical result indicating missing observations or an explicit applicability boundary.

| Code | Meaning & Typical Action |
| --- | --- |
| `unobserved_dependency` | Depends on missing field (`missing`) or short trace; inspect `missing_slots[]` or run `plan-obs --from <h>` then `archsig record` |
| `guarded_operation_requires_model_check` | `verify --all-words` encountered a `when`-guarded `operation` or branch depending on numeric/non-finite state; switch to `archsig tla export` -> `tla ingest` (purely finite-control `Bool`/enum guards are decided directly by `--all-words`) |
| `nonlinear_point_existence_out_of_scope` | Nonlinear polynomial rational/integer point existence over `Q`/`Z` outside prime-power refutation and Hensel–Newton simple-root lifting; linearize, bound finitely, or review constraints |
| `integer_inequality_out_of_scope` | Linear inequality repair over `Z`; model over `Fp(p)`/`Q`, discretize candidates, or review constraints |
| `rational_change_quantification` | Unexpandable quantifier inside rational halfspace repair; bound finite domains explicitly |
| `infinite_presentation_not_finitely_reducible` | Infinite presentation cannot be reduced finitely |
| `unsupported_coeff_ring` | Requested operation does not support the inferred ring (e.g. non-field `Z` in `--closed-scope` or 3-PR merge) |
| `quotient_ideal_out_of_scope` | Parametric quotient ideal membership over `Z` is out of scope (0-parameter `Z` quotients are decided via strong Gröbner bases) |
| `open_condition_in_interaction` | Non-zero condition (`!= 0`, `D(g)`) interacts essentially with minimal conflict analysis |
| `unbounded_search_out_of_scope` | Unbounded search without step bound; pass `max_steps` / `--max-steps N` |
| `constructible_stratification_out_of_scope` | Solution-space shape or dimension is outside automatic stratification |
| `finite_enumeration_out_of_scope` | Candidate space is structurally non-finite |
| `universal_ring_out_of_scope` | Stability check across all numeric domains is out of scope |
| `non_noetherian_infinite_presentation` | Infinite structure not finitely describable blocks local comparison |
| `square_zero_condition_violated` | First-order approximation prerequisite (`M^2 = 0`) is not satisfied |
| `syzygy_out_of_scope` | Dependency lift over an unverified integer family is out of scope |
| `artin_order_out_of_scope` | Insufficient local expansion order or missing linear hypothesis |
| `diagnostics_stratification_out_of_scope` | Diagnostic stratification is out of scope (e.g. unsupported `Z` base) |
| `disconnected_graph_out_of_scope` | Target graph is disconnected or non-simple |
| `unsupported_completion_class` | Missing-value completion class is neither finite table nor affine |
| `operator_not_uniquely_determined` | Transition operator is not uniquely determined across revisions |
| `operator_revision_reuse_rejected` | Operator change prevents SNF reuse; re-run without reuse constraints |
| `empty_interpretation_fiber` | Zero interpretation branches agree with observed snapshot (`proof_scope.vacuously_true_empty_fiber: true`) |
| `visibility_insufficient` | Declared `expose` reads do not factor the invariant; run `compose --visibility` |
| `resource_limit_exceeded` | One of the 50 SHIGURE limits exceeded (e.g. pass `--limit max_enum_points=512` when universally verifying >=257 subjects) |
| `applicability_condition_not_met` | Other explicit mathematical applicability prerequisite failed (see `findings[].detail`) |

## 2. Five Non-Confusion Rules

1. **Unobserved (`missing`) != `0` / `false` / `[]` / `none`**
2. **Complex/algebraic solution != existence of `Q` or `Z` point**
3. **Non-unique solutions (>=2 candidates) != no solution (`refuted`)**
4. **Empty interpretation fiber (0 matching branches) != universally established**
5. **Model re-evaluation (`exact_algebraic_model` / `bounded_model_check`) != proof of unmodeled source behavior**

## 3. All 50 SHIGURE Calculation Limits (`--limit KEY=N`)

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

## 4. Common Diagnostics & Remedies

- **`missing_inputs` (exit `65`)**: `archsig init` creates an empty `archsig.workspace` (`schemas []; laws []; maps [];`). Create your initial `.atoms`, `.law`, and `.archmap` files and register them in `archsig.workspace` (or pass `--schema` / `--law` / `--map`) before running `record` or compute commands.
- **`conflicting_flags` (exit `64`)**: Incompatible mode flags were combined (e.g., `--max-violations` with `--all-violations`, `--why-not` with `--diagnose`/`--optimize`, or `--expose` without `--closed-scope`/`--aliases`). Run `archsig <COMMAND> --help` to check valid combinations per mode.
- **`subject_type_mismatch` (exit `65`)**: A subject ID was re-recorded with a different entity type than its existing definition in the same snapshot or parent `extends` chain. Keep the original entity type or use a distinct subject ID.
- **`conclusion_injection` (exit `65`)**: Remove forbidden conclusion or diagnostic identifiers (such as `is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal`) from `.atoms`/`.archmap` (domain names like `is_valid` are allowed, and `.law` is unaffected), and do not modify `fix`ed fields inside `allow`.
- **`lock_stale` (exit `65`) / `lock` exit `1`**: Inspect changes via `archsig status --freshness` and `diff --impact`; run `archsig lock --relocate` for pure line shifts, or inspect each `stale_content` anchor and run `archsig lock --rehash --anchor "rel/path:L1-L2"` only after verifying its semantics are unchanged (record `v2 extends v1` if semantics changed).
- **`ambiguous_default_snapshot` (exit `64`)**: Pass `--snapshot <ID>` or declare `default_snapshot <ID>;` inside `archsig.workspace`.
- **`stale_handle` (exit `65`)**: Re-run computation after editing input DSL files instead of reusing invalidated handle IDs.
- **`why_not_*` (`solve --why-not` exit `1`)**: Reports all violated constraints without short-circuiting: `why_not_fix_violated` (attempted to alter a `fix`ed field/view), `why_not_allow_out_of_scope` (unreachable under `allow`; `detail.pinned_unspecified_slots` shows coupled baseline-pinned slots when relevant), `why_not_goal_violated` (`goal` or `invertible` failed), and `why_not_invariant_violated` (preserved invariant failed).
- **`tower_lim1_obstruction` (`compose --migrate` exit `1` / `solve --diagnose` diagnostic)**: Every finite prefix is solvable, yet non-unimodular backward transitions prevent a consistent global extension across the entire chain. Review transition factors or boundary compensation rules.
- **`guarded_op_domain_conflict` / `normalization_section_missing` / `normalization_info_loss` (`triage --aliases`)**: Alias pairs whose `when`-guards or successor observations diverge reject quotient merging (`refuted`); valid quotients without a fixed commuting representative (`normalization_section_missing`) or with nontrivial endpoint automorphism kernels (`|K_Y| > 1`, `normalization_info_loss`) report structured diagnostics for normalization design review.
- **`symmetry_lift_h2_obstruction` (`compose --merge` / `--assemble` / `--migrate` exit `1`)**: Individual failover or symmetry steps lift locally, yet their round-trip composition hits a holonomy/`H^2` cocycle obstruction (`failing_word` in `evidence.json` under `holonomy_h2`) preventing a consistent group section. Review edge transitions or fiber compensation maps.
- **`modular_domain_expansion_leak` (`compose --compare-reading --coeff-target` exit `1`)**: Quantizing linear `when`-guards to a finite prime modulus (`Fp(p)`) caused mutually exclusive operations to overlap on new concrete inputs (`detail.leaked_witness_vectors`) or broke unique output assignment (`value_map_descends: false`). Tighten the guards or output formula before modular lowering.
- **`derived_intersection_tor1_nonzero` (`solve --diagnose` warning)**: A common solution exists, yet multiple `invariant` groups overlap redundantly/degenerately (`detail.witness_polys`, `evidence.json` `derived_tor1`), making the design fragile under small specification edits. Deduplicate or decouple the overlapping invariants.
- **`spectral_mode_mismatch` / `spectral_monodromy_obstruction` (`compose --compare-reading` exit `1` / `plan-obs --interpretation` warning)**: Coarse and fine linear transition operators have incompatible frame-invariant eigenmodes (`spectral_mode_mismatch`), or branches varying with a scalar parameter swap eigenvalues so no single global mode can be selected (`spectral_monodromy_obstruction`). Review the transition matrix rules or branch parameter constraints.
- **`duplicate_field_assignment` / `cross_origin_overwrite_blocked` (exit `65`)**: Duplicate field assignments inside the same `subject`/`update` block, or conflicting `llm_candidate` overwrites on a `static_analysis`/`human_adopted` definite slot in the same snapshot, are rejected fail-closed. Prefer `archsig record` over hand-editing `.archmap`, record disagreements with `--candidate`, and resolve via `archsig triage` (or `triage --compare` -> `record --adopt` across observer snapshots) or record a new snapshot with `--extends`.
- **`goal_references_pre_state_of_allowed_slot` / `out_of_scope_subject_violations` (`solve` exit `1`)**: Leaving an `allow`-targeted field unprimed (`x.f`) inside `goal`/`invertible` constrains the pre-change state; always prime post-change targets as `x.f'`. When multiple subjects simultaneously violate an invariant under a single-subject `change`, use `solve --each-violating` for independent multi-subject repair or follow the emitted per-subject `--bind p=@snap/subj` commands in `next_actions[]`.
- **IR subgraph DAG cache (`.archsig/cache/subgraph/`)**: Reuses verified per-patch summaries after localized edits while preserving 1-byte exact identity of `stdout` and `evidence.json` against `--no-cache`.

## 5. Production Modeling & Scaling Best Practices

Seven field-tested habits to get maximum precision and throughput from ArchSig on real repositories:

1. **Split `subject`s per file or component**: Keeping one `subject` per file/class ensures `findings[].locations` pinpoints exact 1-based file line ranges rather than lumping multiple files under one anchor.
2. **Anchor the snapshot base origin to a low-churn file and pass unified diffs at hunk precision**: In `snapshot v1 by o_base`, avoid assigning a frequently edited feature file as `o_base` (editing it fans out `plan-obs --test-cases --from-diff` to all laws). Anchor `o_base` to a low-churn manifest (`package.json`, `Cargo.toml`, `config/manifest.yaml`), attach per-file origins with `subject x: T by o_file`, and pipe `git diff -U0` into `archsig diff --impact --changed-diff -` so edits outside anchored line ranges do not fan out.
3. **Lift outer quantifiers to parameters on large nested `forall`s**: On repositories with hundreds to thousands of entities, prefer `invariant check(s: System, m: Owned<Module, s>) { forall d in owned<Dependency>(s). ... }` over doubly nested `forall` inside a 1-parameter invariant. Parameter-lifted invariants reset evaluation budgets per tuple and scale cleanly across `--jobs N` while remaining 100% byte-deterministic.
4. **Combine `--limit max_enum_points` with `--jobs N` on large workspaces**: The default `max_enum_points` is `256`. For >=257 subjects or nested quantifiers, pass `--limit max_enum_points=4096 --jobs 4` (or persist `limit max_enum_points = 4096;` in `archsig.workspace`).
5. **Separate Law modules by role and split blocking vs. advisory checks with `required` / `optional`**: Put production, comparison, and guarded-operation rule families into separate `law` modules and pass `--law-module <Mod>` (including `compose --merge --law-module`). In production hardening profiles, separate mandatory gates (`invariant required`) from framework dev-default checks or recommendations (`invariant optional`) and run `verify --include-optional` to surface advisories as non-blocking warnings without false-blocking CI.
6. **Ground mechanical facts in `static_analysis`, isolate semantic readings in `llm_candidate`, and converge multi-observer drift**: Anchoring extractable facts in `static_analysis` activates the `cross_origin_overwrite_blocked` guardrail. When independent observers diverge on ambiguous semantic slots, run `archsig triage --compare` to isolate verdict-flipping slots, clarify the operational boundary, and promote the human-confirmed choice with `archsig record --adopt` (`observed via human_adopted`).
7. **Match incremental verification (`verify --from-diff`) to workload shape**: On small workspaces with only lightweight scalar invariants, full `verify` is already fast enough that baseline-loading overhead can match or exceed `verify --from-diff` (both produce identical verdicts). Incremental workflows deliver their biggest gains on heavy pairwise or quantified models, on diff-scoped QA test compression (`plan-obs --test-cases --from-diff`), and on cleanly separating impacted declarations from `unmodeled_changed_path` edits.

## 6. EN / JA Quick Glossary

| English | Japanese | Role |
| --- | --- | --- |
| AAT (Algebraic Architecture Theory) | AAT（代数的アーキテクチャ論） | Mathematical theory constructing architecture geometry from Atoms and Laws |
| SHIGURE | SHIGURE | The latest edition of AAT incorporating schemes and stacks |
| SHIGURE engine | SHIGURE エンジン | The Rust implementation of SHIGURE |
| ArchSig | ArchSig | The CLI tool powered by the SHIGURE engine |
| Schema (`*.atoms`) | スキーマ / Atom 定義 | Shared types, meanings, ownership, alignments |
| Law (`*.law`) | 設計ルール / Law | 7-primitive architecture specification |
| ArchMap (`*.archmap`) | 観測データ / ArchMap | Source-anchored facts, candidates, interpretations, traces |
| `established` / `refuted` / `undetermined` | 成立 / 反証 / 判定不能 | Primary three-valued verdicts |
| `Origin.mode` | 事実の区分 | `observed` / `proposed` / `specification` |
| `Origin.kind` | 取得手段 | `static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted` |
