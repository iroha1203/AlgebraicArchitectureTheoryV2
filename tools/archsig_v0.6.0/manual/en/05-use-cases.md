# Chapter 5: Practical Use Cases (All 9 Scenarios)

[<- Chapter 4: Inputs & Outputs](04-inputs-and-outputs.md) | [Back to Contents](README.md) | [Next: CLI Reference ->](06-cli-and-queries.md)

The bundled [verify-assets.sh](../../skills/archsig-observe/scripts/verify-assets.sh) script reproduces every scenario below end-to-end using only Unified DSL inputs and `archsig.response/1` outputs.

---

## Use Case 1: Basic Design-Rule Check & Guarded Relevance
- **Assets**: `skills/archsig-observe/assets/uc1-basic-rules/`
- **Flow**:
  1. Run `archsig record --map maps/billing.archmap --snapshot v1 --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 --subject inv_ok:Invoice --set ...` (supports reusing `--origin` with fact-level `--at`, `--batch <FILE|->`, and automatic `archsig.lock` updates).
  2. `archsig verify --snapshot v1 -H` returns `established` (exit `0`), keeping `when`-filtered entries distinct as `not_applicable`.
  3. Recording an over-cap invoice in `v2 extends v1` yields `refuted` (exit `1`) with 1-based `locations[]`.

## Use Case 2: Missing-Fact Partial Evaluation, All-Word Safety & Closed-Scope Proof
- **Assets**: `skills/archsig-observe/assets/uc2-partial-safety-closed/`
- **Flow**:
  1. `archsig verify --snapshot v_miss` returns `undetermined` (exit `2`) with `missing_slots[]` and suggests `plan-obs --from <handle>`.
  2. Conflicting unverified candidates (`v_part`) extract minimal inconsistent subsets (MUS) via the `partial` backend.
  3. `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` computes stabilization word length $m_0$, maximal safe state schemes, per-location closure identities, and shortest counterexample words on both unguarded and finite-control (`Bool`/finite `data`/`Option`/tuple) guarded piecewise-polynomial `operation`s.
  4. `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` checks external-independent repair impossibility via the 2-cell complex and dual functional.

## Use Case 3: Pre-Edit Repair Search, Optimization & Future Requirements
- **Assets**: `skills/archsig-observe/assets/uc3-solve-optimize-future/`
- **Flow**:
  1. `archsig solve --change Rules.fix_pair --snapshot v0` returns `established` (exit `0`) with indexed candidates `h_...#0, #1, ...`; chain `show h#0`, `explain h`, and `verify --on h#0` (supports mixed finite `Bool`/`data` + `Z`/`Q`/`Fp` parameters, large-prime `Fp(p)` polynomial systems, and Hensel–Newton simple-root lifting over `Z`/`Q`).
  2. Unsolvable constraints (`Rules.unsat_chg`) with `--diagnose` return `refuted` (exit `1`), `empty_witness` (including `Fp`-Gröbner, orthogonal-idempotent global emptiness, and `Z` prime-power obstructions `hensel_local_obstruction`), periodic-chain global consistency obstructions (`tower_lim1_obstruction`), and minimal conflicting clauses; even when a common solution exists, `--diagnose` flags redundant/degenerate rule overlaps (`derived_intersection_tor1_nonzero`) as warnings. `solve --change Rules.fix_pair --why-not s.slot=val` explains all violated `fix`/`allow`/`goal`/`invertible`/`invariant` constraints for a specific rejected assignment without short-circuiting.
  3. `--optimize scope[,cost]` computes inclusion-minimal repair scopes and Pareto frontiers (coupled multi-patch models automatically use Ariadne local elimination and `.archsig/cache/subgraph/` DAG caching with byte-for-byte identity to `--no-cache`); `--future-req ... --compare-law AltRules` computes first-order lifting obstructions and smooth charts.

## Use Case 4: Lock Freshness, Safe Relocation, Impact & Internal Replacement
- **Assets**: `skills/archsig-observe/assets/uc4-freshness-diff-replace/`
- **Flow**:
  1. Editing or shifting source lines causes `archsig status --freshness` to flag `line_shifted` or `stale_content` (exit `1`), while plain `archsig lock` refuses to overwrite existing drifted digests.
  2. Pure line shifts are tracked atomically across `.archmap` and `archsig.lock` with `archsig lock --relocate`.
  3. `archsig diff --impact` pinpoints affected declarations on the Unified IR dependency graph; `archsig diff v0 v1 --snf-reuse` compares snapshots and reuses operator-invariant SNF decompositions.
  4. `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` checks boundary-preserving internal implementation swaps.

## Use Case 5: Multi-Source Conflict Triage & Resolution Diff
- **Assets**: `skills/archsig-observe/assets/uc5-triage-conflicts/`
- **Flow**:
  1. `archsig record --map maps/cfg.archmap --snapshot v1 --candidate --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 --set o1.discount=10`.
  2. `archsig triage --snapshot v1` returns `refuted` (exit `1`), ranking conflicts (`high_llm_candidate` first) with 1-based source locations and minimal support sets.
  3. After human inspection, `--remove candidate` or `record --snapshot v2 --extends v1` resolves inherited candidates, and `archsig diff v1 v2` confirms improvement to `established`.

## Use Case 6: Multi-Team Assembly, PR Merging, Visibility & Staged Migration
- **Assets**: `skills/archsig-observe/assets/uc6-compose-migrate/`
- **Flow**:
  1. `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` integrates team models.
  2. `archsig compose --merge <h1#0> <h2#0>` (also supports 3+ PR handles, nonabelian multi-patch overlaps, and `symmetry` holonomy / round-trip lift checks over reversible protocols) merges concurrent repairs and symmetry swaps cleanly.
  3. `archsig compose --visibility` computes minimal additional interface reads; `archsig compose --migrate ... --max-steps 2` plans staged rollouts with bridge/concurrency budgets and detects $\lim^1$ global consistency obstructions on periodic correspondence chains (preventing false `established` from finite prefixes alone). `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` detects modular-arithmetic guard intersection leaks, non-unique output descent, and frame-invariant transition mode mismatches.

## Use Case 7: Polyglot Cross-Service Consistency & Alias Triage
- **Assets**: `skills/archsig-observe/assets/uc7-multilang-aliases/`
- **Flow**:
  1. Anchoring observations across `.go`, `.ts`, and `.rs` yields identical `verify` outcomes regardless of source language.
  2. `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias` flags unsound alias hypotheses via contextual equivalence, `when`-guard domain mismatches (`guarded_op_domain_conflict`), missing normalization sections, and hidden observation-preserving symmetries.

## Use Case 8: Guarded Transitions & TLA+ (TLC) Round-Trip
- **Assets**: `skills/archsig-observe/assets/uc8-tla-bridge/`
- **Flow**:
  1. Running `verify --all-words` on a `when`-guarded `operation` whose guard/branch depends on numeric or unbounded values (e.g., `d >= 1`) returns `guarded_operation_requires_model_check` (exit `2`) and suggests `tla export` (while purely finite-control `Bool`/enum guards are decided directly without TLC).
  2. `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` emits `.tla`, `.cfg` (deadlock checking enabled by default; disable with `--no-check-deadlock`), and `tla-mapping.json` for `Z`, `Bool`, nullary finite `data` enums, and non-recursive `view`s.
  3. `archsig tla ingest --mapping ... --tlc-log ... --map ... --record-entity ClaimSchema.TlcCheckRecord` also reads outputs under a workspace directory separate from `workspace.root` and records counterexamples (`refuted`) or bounded passes (`established` with `proof_scope.bounded = true`).

## Use Case 9: Adaptive Observation Planning, Empty Fiber, Linear Realization & Integer Obstructions
- **Assets**: `skills/archsig-observe/assets/uc9-plan-obs-trace-int/`
- **Flow**:
  1. `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` computes minimal cost-ordered observation plans, adaptive decision trees, and parametric linear transition mode-swapping warnings (`spectral_monodromy_obstruction`) (and returns `empty_interpretation_fiber` + `vacuously_true_empty_fiber: true` when 0 branches match).
  2. `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` reconstructs minimal linear realizations via Hankel matrices.
  3. `archsig solve --change CellZR.fix_z --target CellZR.odd_z` (`2 * z == 1` over `Z`) detects prime-power `mod p^a` integer obstructions without falsely solving over `Q`.
