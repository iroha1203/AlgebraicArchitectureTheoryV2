# Goal Routing and SHIGURE Operation

For the 5 non-confusion rules, layer separation, and conclusion-injection bans, see [SKILL.md](../SKILL.md#3-layer-boundaries-and-non-negotiable-rules). Never select internal solver backend identifiers manually—author Unified DSL inputs (`*.atoms`, `*.law`, `*.archmap`) and invoke one of the 6 compute commands (plus `tla export`/`ingest`); ArchSig automatically selects exact backends, proves or refutes hypotheses, or fails closed (`undetermined`, exit `2`).

## 1. Natural-Language Problem -> DSL + Command Chain Routing

| User Question / Engineering Goal | Key DSL Constructs Needed | Command Chain & Next Steps |
| --- | --- | --- |
| **"Does current code satisfy rule R?"** | `entity`, `invariant required` (`when`), `observed` snapshot (`complete` for `forall x: E`) | `archsig fmt --check` -> `archsig verify --snapshot v1` (`0` held, `1` counterexample + 1-based `locations`, `2` missing slots / missing `complete` -> `plan-obs --from h` or `record --complete`) |
| **"Find minimal missing observations to decide R"** | Unobserved (`missing` / omitted) fields, or `interpretation` branches / `trace` | `archsig plan-obs --from <verify_handle>` (with 4-tier feasibility/uniqueness analysis) or `plan-obs --interpretation <id> [--adaptive]` or `plan-obs --from-trace <id> --max-state-dim N --check-minimality` |
| **"How can we fix a violation cleanly / at minimal cost?"** | `change` with `fix`, `allow ... [cost C]` (including mixed `Bool`/finite `data` + `Z`/`Q`/`Fp`), optional `goal`/`invertible` | `archsig solve --change <Law.chg> --snapshot v1 [--optimize scope,cost]` (orthogonal idempotent encoding, `Z`/`Q`/`Fp`-Gröbner, `Fp` algebraic solve, and Hensel–Newton lift for nonlinear `Z`/`Q`) -> `archsig show <h>#0 --evidence` -> `archsig verify --on <h>#0` -> apply to code -> `record v2 extends v1` -> `diff v1 v2` |
| **"Why is this change impossible?"** | Infeasible constraints, nonlinear `Z` congruence obstruction, or `Z` integer obstructions | `archsig solve --change <Law.chg> --diagnose [--rational-relax]` -> returns `empty_witness`, MUS, `hensel_local_obstruction`, or prime-power obstruction (`mod p^a`) |
| **"Will our fix survive future requirement F?"** | Secondary `invariant` `F` and `--compare-law` | `archsig solve --change <Law.chg> --future-req <Law.future> [--req-dir k=v] [--compare-law <AltLaw>]` |
| **"Static analyzer, LLM reading, and spec disagree"** | `candidate` facts (`proposed via llm_candidate`), `observe_cost` in Law | `archsig record --candidate ...` -> `archsig triage --snapshot v1` -> inspect `high_llm_candidate` MUS -> `record --remove candidate ...` or `record --snapshot v2 --extends v1` -> `diff v1 v2` |
| **"Could two symbols / services refer to the same entity?"** | `correspondence`, `expose`, `candidate alias a == b` | `archsig triage --aliases --correspondence <Law.c> --expose <Law.e>` -> returns alias equivalence classes & separating attributes |
| **"Do service/team snapshots agree & combine safely?"** | Multiple snapshots + `correspondence` | `archsig compose --assemble --correspondence <c> --snapshots s1,s2 --join a.id==b.ref` (if `visibility_insufficient`, run `compose --visibility`) |
| **"Can concurrent PRs A and B merge without conflict?"** | Independent `solve` handles `h1#0`, `h2#0`, `h3#0` | `archsig compose --merge h1#0 h2#0 [h3#0] [--correspondence ...]` -> checks commutation and multi-PR compatibility |
| **"Can we swap internal implementation without breaking the public API?"** | `expose pub_api` + `BeforeLaw` & `AfterLaw` | `archsig compose --internal-replace --expose <Law.pub> --before-law <ModA> --after-law <ModB>` |
| **"Check safety across all command sequences / guarded state machine"** | Unguarded or finite-control (`Bool`/enum) guarded polynomial `operation` (`--all-words`), or numeric-guarded `operation` (`tla`) | `archsig verify --all-words ...` -> directly decides unguarded and finite-control piecewise-polynomial systems (`m0`, closure identities, counterexample words); if exit `2` (`guarded_operation_requires_model_check`), run `tla export` -> TLC -> `tla ingest` -> `verify` |
| **"Plan a zero-downtime staged migration"** | `migration` (`phase`, `step`, `bridge`, `max_steps`) | `archsig compose --migrate <Law.mig> [--correspondence <c>] --max-steps N --snapshots v1` |
| **"What rules might break after editing files X, Y?"** | Updated repo files + existing `archsig.lock` | `archsig status --freshness` -> `archsig diff --impact --changed X,Y` -> `lock --relocate` or re-observe `v2 extends v1` -> `diff v1 v2` |
| **"Check whether two rule formulations preserve equivalence across levels"** | Coarse vs fine `law` modules + `correspondence` | `archsig compose --compare-reading --coarse <ModA> --fine <ModB> --correspondence <c>` |

## 2. Practical Tuning Guidelines

- **Coefficient discipline**: `solve` over `Z` never silently rounds `Q` solutions; use `--rational-relax` explicitly only when rational comparison is desired.
- **Resource limits**: On `resource_limit_exceeded` (exit `2`), read `next_actions[]` (`limit_name`, `observed`) before tuning with `--limit KEY=N` (or `limit KEY = N;` in `archsig.workspace`).
- **Parallel determinism**: Pass `--jobs N` to speed up multi-tuple verification/triage/`fmt` safely; `stdout` and `evidence.json` remain byte-identical to `--jobs 1`.
