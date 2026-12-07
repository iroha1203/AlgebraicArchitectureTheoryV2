# Goal Routing and SHIGURE Operation

Users never choose internal backend names or solver-specific formats. Run one of the 6 compute commands on Unified DSL inputs (the 7 primitives plus `candidate`/`interpretation`/`trace`), and the compiler automatically selects and verifies the best backend (finite, linear, integer SNF, polynomial, lattice obstruction, minimal realization, etc.) from the Unified IR and types.

---

## 1. Goal-to-Command Routing Table

| Goal | Command & Key Flags | Auto-Selected Backends | Primary Outputs & Handle Chaining |
| --- | --- | --- | --- |
| **1. Rule checks, view evaluation, partial evaluation** | `archsig verify [--snapshot S] [--target DECL] [--eval VIEW] [--bind P=@S/subj]` | `basic_eval` / `partial` (when slots are missing) | `established` / `refuted` (1-based `locations`) / `undetermined` (`missing_slots` + `plan-obs --from`) |
| **2. All-words safety & closed-scope infeasibility** | `archsig verify --all-words [--entity E] [--param-val K=V] [--dual-probe]` / `verify --closed-scope --expose ... --change ...` | `safe_scheme` / `open_repair` | Stability word length $m_0$, maximal safe scheme, dual-functional infeasibility proof; suggests `tla export` for guarded ops |
| **3. Repairs, minimal scopes, optimization, diagnosis, future requirements** | `archsig solve --change DECL [--diagnose] [--optimize scope,cost] [--future-req DECL --req-dir ... --compare-law ...] [--rational-relax]` | `finite_repair` / `snf` / `rational_halfspace` / `shigure_solve`+`preservation` / `interaction`+`integer_obstruction`+`lift`+`artin` / `repair_obs` / `multi_lift` | Multiple candidates (`h#0, h#1, ...` -> `verify --on h#0`); `empty_witness` + prime-power obstruction / MUS on `refuted`; Pareto frontier |
| **4. Multi-source conflict triage & contextual alias equivalence** | `archsig triage [--snapshot S] [--target DECL]` / `triage --aliases --correspondence ... [--expose ...] [--context-closed]` | `multisource` / `occurrence` | Higher-order conflict MUS, minimal supports, prioritized `findings[]` (1-based `locations`), alias equivalence classes & separating attributes |
| **5. Multi-owner assembly, PR merge, visibility, internal replace, staged migration, reading comparison** | `archsig compose --assemble\|--merge\|--visibility\|--internal-replace\|--migrate\|--compare-reading ...` | `assemble`+`assemble_map` / `diagram` / `multi_lift` (3+ PRs, non-commutative overlap) / `visibility` / `open_repair` / `path`+`transfer`+`migration_plan`+`tree_groupoid` / `diagnostics`+`atlas`+`integer_obstruction` | Assembled model, merged parameters, minimal extra exposed reads, boundary-fixed replacement counterexamples, optimal migration path, harmonic lower bounds |
| **6. Minimal observation plan, multi-interpretation, minimal linear realization, diff** | `archsig plan-obs --from H \| --interpretation ID [--adaptive] \| --from-trace ID [--max-state-dim N] [--compare ...] [--check-minimality] \| --check-fibers` / `archsig diff --impact \| <s1> <s2>` | `needed`+`observe` / `robustness`+`chevalley`+`observations` / `hankel_realization` / `check_fibers` / `revision` | Missing slots, 4-region classification, adaptive decision tree, minimal linear realization & shortest separating word, precise impact, SNF reuse diff |

---

## 2. Coefficient Domains, Strict Typing, and `undetermined` Rules

1. **Never conflate `Z` and `Q`**: Integer (`Z`) repairs search only for integer solutions. If solvable over `Q` but unsolvable over `Z`, ArchSig returns `refuted` with a finite prime-power obstruction `mod p^a` instead of rounding. Pass `--rational-relax` explicitly when you want a rational comparison.
2. **Never turn `missing` into `0` or `false`**: When missing observations block a decision, ArchSig returns `undetermined` (exit `2`) with `missing_slots[]`. `partial` decides only what three-valued logic determines and leaves the rest undecided.
3. **Distinguish multiple solutions from no solution**: `solve` with 2+ valid solutions returns `established` (exit `0`) with candidates (`#0`, `#1`, ...), never `refuted`. Only 0 solutions returns `refuted` (exit `1`) with `empty_witness`.
4. **No vacuous success on empty fibers**: When 0 branches in `plan-obs --interpretation` match the observations, ArchSig returns `verdict: "undetermined"`, `empty_interpretation_fiber`, and `proof_scope.vacuously_true_empty_fiber: true`, never `established`.
5. **Separate model re-evaluation from real-code testing**: `proof_scope.scope_kind = "exact_algebraic_model"` certifies mathematical model re-evaluation. After applying changes to real code, always `record` a new snapshot and verify with `archsig diff` and tests.

---

## 3. Tuning Resource Limits

When `resource_limit_exceeded` (exit `2`) occurs, `next_actions[]` reports the exceeded key, limit, and observed count. Before raising limits blindly, check whether the problem can be split or scoped, then adjust with `--limit KEY=N` (or `limit KEY = N;` in `archsig.workspace`). Use `--jobs N` for faster parallel execution (output and `evidence.json` remain byte-identical to `--jobs 1`).
