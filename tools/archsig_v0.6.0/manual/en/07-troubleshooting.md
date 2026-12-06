# Chapter 7: Troubleshooting, Boundaries & Glossary

This chapter covers how to diagnose `undetermined` verdicts, known boundaries, all 50 SHIGURE resource limits, common pitfalls, and the English/Japanese terminology mapping.

---

## 7.1 Diagnosing `undetermined` Verdicts

When a SHIGURE query returns `undetermined` (exit code `2`), inspect `answers[].reasons[]` for the exact reason code and remediation hint.

### The Three Most Common Causes

1. **Missing observations (`unobserved_dependency`)**: Required fields are absent from the ArchMap. Run `needed($id)` or `archsig inspect` to list missing slots, observe them from source code, and re-run.
2. **Resource limit exceeded (`resource_limit_exceeded`)**: Exceeding any of the 50 `--shigure-limit` keys across all 6 categories returns exit code `2`, top-level `status: "partial"`, answer `status: "undetermined"`, and `silence_reason.code = "resource_limit_exceeded"`. Check `limit_name` in `details`/`silence_reason`, then raise it with `--shigure-limit <limit_name>=<value>` or decompose the model into smaller modules.
3. **Out of decidable scope (`applicability_condition_not_met`, etc.)**: The expression or domain falls outside the solver's guaranteed scope. ArchSig never approximates silently—simplify/re-encode the expression, switch to basic checks, or use TLA+ where appropriate.

### All 21 Undetermined Reason Codes

| Reason code | Cause | Recommended action |
| --- | --- | --- |
| `unobserved_dependency` | Required `observed` coordinates are missing (`missing_slots`) | Inspect missing slots with `needed($id)` / `inspect` and observe them from source |
| `resource_limit_exceeded` | Any of the 50 `--shigure-limit` resource caps exceeded (`limit_name` identifies the key) | Raise the cap via `--shigure-limit <limit_name>=<value>` or split into smaller subproblems |
| `applicability_condition_not_met` | Unmet precondition, including unsupported syntax in automatic conversion (guards, inequalities, `if`/`match`, quantifiers, or `rat(n,d)` outside `Q` / with non-literal args) | Run `--detail full` or `inspect --result DIR --evidence` to inspect `applicability[]`, then reformulate or use standard queries |
| `nonlinear_point_existence_out_of_scope` | Nonlinear polynomial point existence over `Q_points` or `Z_points` | Linearize or bound variables, or evaluate separately over `algebraic_closure` / `Fp_points(p)` |
| `unsupported_coeff_ring` | Coefficient ring unsupported by the selected query (e.g. `Fp(p)` in auto-conversion) | Align `domain` in the Law to a supported ring (`Q`, `Z`, or prime `Fp(p)`) |
| `quotient_ideal_out_of_scope` | Quotient-ring ideal membership outside scope (e.g. parametric state-law quotients over `domain Z`) | Use `domain Q` where representable, or simplify/split quotient relations |
| `unbounded_search_out_of_scope` | Unbounded search (e.g. `shigure path` missing `length`, or `old_word_lift` missing `max_length`) | Specify explicit `length` / `max_length` or restrict candidates to a finite domain |
| `finite_enumeration_out_of_scope` | Finite enumeration or candidate space is theoretically/structurally non-finite | Narrow the candidate space or observe more slots in ArchMap (resource limits use `resource_limit_exceeded`) |
| `open_condition_in_interaction` | Open conditions (`invertible` or inequalities) enter interaction analysis essentially | Reformulate open conditions into closed equations or finite case checks |
| `universal_ring_out_of_scope` | All-ring stability check not applicable (existential or unsupported nonlinear case) | Evaluate over explicit coefficient rings (`Q`, `Z`, `Fp(p)`) |
| `unsupported_completion_class` | Candidate space in `shigure_partial` is neither `finite_table` nor `affine` | Restrict the model to a `finite_table` or `affine` representation |
| `operator_not_uniquely_determined` | Shared records in `shigure_revision` do not uniquely determine the repair operator | Record the missing operator-determining facts in the shared section |
| `operator_revision_reuse_rejected` | `force_reuse = true` requested when the repair operator itself changed | Remove `force_reuse` and recompute from the updated operator via `run` or `reobserve` |
| `infinite_presentation_not_finitely_reducible` | Infinite presentation cannot be finitely reduced via Gröbner bases | Add degree bounds / finite-quotient assumptions or isolate a finite subproblem |
| `non_noetherian_infinite_presentation` | Non-Noetherian infinite presentation prevents deducing local isomorphism from finite tests | Scope to a finitely generated sub-presentation and keep infinite conclusions reserved |
| `constructible_stratification_out_of_scope` | Constructible stratification/projection exceeds supported dimension or branching | Lower dimension or fix parameter slices before evaluating |
| `square_zero_condition_violated` | First-order lift lacks the square-zero condition (`M^2 = 0`) or extension homomorphism | Remove higher-order product terms or fix the `extension` table/order |
| `syzygy_out_of_scope` | Syzygy generator calculation outside theoretical scope (e.g. unverified `Z` family or non-commutative input) | Verify commutative-ring and finite-generation preconditions and isolate unverified `Z` relations |
| `artin_order_out_of_scope` | Artin test `max_order` insufficient or linearity preconditions unmet | Adjust `max_order` or verify linearity preconditions |
| `diagnostics_stratification_out_of_scope` | Diagnostic stratification outside theoretical scope (e.g. `base_domain = Z`) | Use a field `base_domain` (`Q` or `Fp(p)`) or fix invariant parameters |
| `disconnected_graph_out_of_scope` | Graph in `shigure_atlas` is disconnected or violates simple-digraph preconditions | Split and analyze each connected component separately |

---

## 7.2 Known Boundaries

ArchSig returns `undetermined` (exit `2`) or explicit validation/unsupported errors (exit `65`/`69`) for the following areas rather than approximating:

- **Integer linear inequalities**: Repair search and SHIGURE auto-conversion over `<`, `<=`, `>`, `>=` on `Z`.
- **Rewiring references, owners, or collections**: Mutating `Ref`, `owner`, `Map`, or subject rosters via `change` (except finite `design.*` choices combined with `assemble`).
- **Nonlinear rational/integer point existence**: Nonlinear solving over `Q_points` / `Z_points`.
- **Unsupported syntax in SHIGURE auto-conversion**: Guarded `change` or `when`-guarded `law required`, inequalities, `if`/`match`, quantifiers, and non-scalar domains. (`rat(n, d)` constants with integer literals and `d > 0` are supported across all five auto-converted queries and `change` bodies in domain `Q`; only non-`Q` domains, non-literal arguments, or `d <= 0` fall outside scope.)
- **Fail-closed `impact` classification**: Nonlinear, complex, or unexpanded SHIGURE expressions are conservatively classified as `affected` to prevent missed invalidations.
- **Unsupported `tla export` types/constructs**: Non-scalar types (`Ref`, `List`, `Set`, `Map`, `Option`, `Data`, `Term`, `Q`, `Fp`, `Text`) and quantifiers, `match`, `let`, or function calls exit with `69`.

---

## 7.3 SHIGURE Resource Limits (All 50 Keys)

Set via `--shigure-limit KEY=N` or `shigure_limits` in `archsig.project/1` (positive integers only; `0` or non-numeric values fail with exit code `64`). Exceeding any of the 50 keys below uniformly produces exit code `2`, top-level `status: "partial"`, answer `status: "undetermined"`, and `silence_reason.code = "resource_limit_exceeded"` with `limit_name` identifying the exceeded key. Defaults are shown in parentheses:

| Category | Keys (default) |
| --- | --- |
| Polynomials, Coefficients, Gröbner / Syzygy | `max_bigint_bits` (`16384`), `max_poly_terms` (`16384`), `max_buchberger_pairs` (`4096`), `max_syzygy_pairs` (`4096`), `max_lift_basis_terms` (`28`) |
| Constructible Sets, Projection & Quotients | `max_constructible_strata` (`128`), `max_combined_strata` (`128`), `max_image_branches` (`64`), `max_image_y_pairs` (`256`), `max_quotient_branches` (`64`), `max_quotient_y_pairs` (`256`) |
| Point Enumeration, Rational Roots, Paths, Word Lifts & Migration Planning | `max_fp_points` (`65536`), `max_enum_points` (`256`), `max_rational_root_coeff` (`1000000000`), `max_rational_root_divisors` (`4096`), `max_path_candidates` (`512`), `max_word_lift_skeletons` (`256`), `max_migration_vertices` (`16`), `max_migration_states` (`1024`), `max_treewidth_bag_tuples` (`65536`) |
| Artin, Diagnostic Strata & Dimension Realization | `max_artin_dim` (`256`), `max_diagnostic_partitions` (`128`), `max_dim_realization_vertices` (`16`) |
| Multi-Interpretation Families, Observation Selection & Adaptive Repair-Obs | `max_obs_realizations` (`256`), `max_obs_candidates` (`256`), `max_obs_indices` (`16`), `max_subset_steps` (`65536`), `max_adaptive_states` (`65536`), `max_pareto_scopes` (`256`) |
| Equivalence, Partial Evaluation, Revision Reuse, Conflict Prioritization, Visibility Completion, Safe Schemes, Multi-Lifts, Open Repair, Hankel Realization & Integer Obstruction | `max_congruence_steps` (`10000`), `max_set_partitions` (`4096`), `max_completions` (`4096`), `max_revision_completions` (`4096`), `max_support_completions` (`4096`), `max_hitting_set_steps` (`50000`), `max_hitting_set_results` (`4096`), `max_mus_records` (`14`), `max_affine_mus_records` (`16`), `max_visibility_candidates` (`16`), `max_visibility_table_rows` (`1024`), `max_safe_scheme_word_length` (`16`), `max_safe_scheme_generators` (`128`), `max_fitting_minors` (`1024`), `max_nonabelian_group_search` (`65536`), `max_open_repair_cells` (`256`), `max_open_repair_scopes` (`64`), `max_hankel_words` (`512`), `max_hankel_dim` (`64`), `max_int_obs_dim` (`32`), `max_prime_factor_steps` (`65536`) |

---

## 7.4 Common Pitfalls & Fixes

| Pitfall | What happens | How to avoid it |
| --- | --- | --- |
| **Confusing `on` with `bind`** | `on=@v/target` selects the change root only; unbound Law parameters remain universally quantified over all matching subjects (across snapshots). | Add `bind.p=@v/target` if the rule applies only to one subject. If it applies globally, failures on other subjects are genuine counterexamples. |
| **Misreading `not_applicable`** | A false `when` guard exits `0` with `applicability: "not_applicable"`. | Never equate exit `0` with a proved rule without checking `applicability`. |
| **Confusing non-unique `repair` with unsolvable** | `repair` returns `refuted` when multiple solutions exist, even though `existence == established`. | Use `prepare` -> `solve` -> `candidate` -> `apply` whenever multiple solutions are possible. |
| **Treating an empty candidate space as verified** | In `shigure_robustness`, an empty candidate space (`vacuously_true_empty_fiber == true`) looks universally true vacuously. | Always check `fiber_non_empty.non_empty`; investigate contradictory assumptions when it is `false`. |
| **Conclusion injection or missing `Origin.kind`** | Writing computed terms (`residual_ideal`, `minimal_supports`, etc.) in inputs or omitting `Origin.kind` for SHIGURE origins fails with exit `65`. | Keep ArchMap strictly to raw facts and always declare `Origin.kind`. |
| **Partial `cost` on `Snapshot.candidates`** | Putting `cost` on only some candidates fails auto-conversion with exit `65`. | Specify `cost` on every candidate or omit it from all of them. |
| **Shell expansion of `$id`** | Double-quoting `--ask "need=needed($sh)"` lets the shell replace `$sh` with an empty string. | Always single-quote (`--ask 'need=needed($sh)'`) or use `--ask-file`. |
| **Overwriting an old snapshot in place** | Replacing old values inside the same snapshot breaks before/after comparisons and provenance checks. | Create a new snapshot (or a `base` delta snapshot) for the new revision and run `reobserve`. |

---

## 7.5 Glossary & EN/JA Terminology Table

| English term | Japanese term | CLI / DSL / JSON identifier | Description |
| --- | --- | --- | --- |
| **ArchSig** | ArchSig | `archsig` | Architecture verification CLI |
| **SHIGURE** | SHIGURE | `shigure`, `shigure_*` | Built-in algebraic and constraint solver engine |
| **Atom definition** (schema) | Atom 定義（スキーマ） | `archsig.atom-definition/1` | Shared schema declaring observable vocabulary, types, and meanings |
| **Atom** (observed fact) | Atom（観測事実） | `atoms[]` | One raw fact paired with source location and acquisition method |
| **ArchMap** (observation snapshot) | ArchMap（観測データ） | `archsig.archmap/2` | JSON snapshot holding observed facts and conflict candidates |
| **Law** (rule) | Law（ルール） | `archsig.law/2` | DSL file generalizing specs, requirements, conventions, invariants, and allowed changes |
| Rule set (rule module) | ルールセット | `reading <Name>` | Named namespace unit inside a Law file |
| Established / Refuted / Undetermined | 成立 / 反証 / 判定不能 | `established` / `refuted` / `undetermined` | ArchSig's three-valued verdicts |
| Undetermined reason | 判定不能理由 | `answers[].reasons[]` | Reason code and hint explaining an `undetermined` verdict |
| Fact category | 事実の区分 | `Origin.mode` | `observed`, `proposed`, or `specification` |
| Acquisition method | 取得手段 | `Origin.kind` | `static_analysis`, `runtime_observation`, `llm_candidate`, or `human_adopted` |
| Multi-source conflict candidates | 複数情報源の競合候補 | `Snapshot.candidates` | Unverified competing facts from different sources |
| Conflict prioritization | 競合の確認優先度付け | `shigure_multisource`, `triage_items` | Detecting multi-source contradictions and ranking review items |
| Minimal support set | 最小の根拠セット | `minimal_supports`, `min_cost_supports` | Smallest fact sets sufficient to establish a conclusion |
| Impact scope | 影響範囲 | `invalidation_cone`, `archsig impact` | Rules and queries whose verdicts may change after file edits |
| Post-change re-verification | 変更後の再検証 | `archsig reobserve`, `shigure_revision` | Comparing before/after snapshots and tracking verdict transitions |
| Equivalence & alias analysis | 同値性・別名解析 | `shigure_occurrence` | Context-based equivalence classification and attribute separation |
| Partial evaluation with missing values | 未観測値を含む部分評価 | `shigure_partial` | Three-valued evaluation and MUS extraction under missing data |
| Solution search domain | 解の探索ドメイン | `point_domain` | Number domain for solution search (`Q_points`, `Z_points`, `Fp_points(p)`, `algebraic_closure`, `universal_ring`) |
| Unsatisfiability certificate | 解なしの検算証拠 | `empty_witness` | Machine-checked proof that no valid solution exists |
| Mathematical model re-evaluation | モデル上の検算 | `mathematical_model_reevaluation` | Re-checking restored solutions inside the mathematical model (distinct from real-code verification) |
| SHIGURE resource limits | SHIGURE 計算上限 | `--shigure-limit`, `shigure_limits` | The 50 solver budget caps |

---

Previous: [Chapter 6: CLI & Query Reference](06-cli-and-queries.md) | [Index](README.md) | [日本語マニュアル](../ja/README.md)
