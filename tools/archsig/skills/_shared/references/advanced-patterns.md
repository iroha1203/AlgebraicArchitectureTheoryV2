# Advanced Modeling Patterns & Production Engineering Playbook

Read [Core Rules](core-rules.md) for provenance, layer boundaries, and freshness rules. Everyday basics—specification compliance (`verify`), layered dependency checks, PR diff checks (`diff --impact`), Law-driven QA (`plan-obs --test-cases`), and visualization (`$archsig-visualize`)—are the right starting point for adopting ArchSig. This reference shows how to grow that **same unified model** into high-leverage architectural computation and documents field-tested modeling practices for production CI.

## 1. Growing From Everyday Basics to High-Leverage Computation

Start with everyday specs, architectural conventions, or PR diffs, and feed mechanical facts from linters/type checkers via `static_analysis`. Rather than stopping at isolated single-file arithmetic or standalone syntax checks that unit tests and linters already cover, grow the same `.atoms` / `.law` / `.archmap` model into **architectural and distributed-system computations** that linters, `git merge`, and standalone LLM reviews systematically miss:

| High-Leverage Problem Class | Why Ordinary Tools Miss It | ArchSig Workflow |
| --- | --- | --- |
| **Coupled-constraint non-regression repair** | Fixing one service timeout, pool limit, or policy locally breaks another service's SLA or safety band | `verify` -> `solve --why-not` (block naive edits before coding) -> `solve` / `--optimize scope,cost` -> `solve --from <pareto>#0` -> `verify --on` |
| **Higher-order ($k$-way) concurrent PR merge conflicts** | Disjoint diffs pass `git merge` and every 2-way pair passes, yet combining 3+ PRs breaks a global budget or invariant | `solve` per PR -> `compose --merge h1#0 h2#0 h3#0 [--law-module Base]` |
| **Cross-boundary / non-code polyglot hardening** | Linters stop at language boundaries; Terraform, K8s YAML, Dockerfiles, and app code drift apart | Single `.atoms`/`.law` spanning all layers -> `verify` (pinpoints 1-based lines across files) -> `diff --impact` -> `plan-obs --test-cases --from-diff` |
| **Pre-implementation architecture selection & zero-downtime migration** | Present-day tests pass on designs that lose extensibility under next quarter's requirement or rely on unsafe 1-step cutovers | `solve --future-req <Law.future> --compare-law <AltLaw>`, `compose --internal-replace`, `compose --migrate --max-steps N` |
| **Mathematical impossibility proofs & black-box restoration** | Heuristic edits loop on unsatisfiable specs (e.g., integer-only shard/capacity gaps) or opaque legacy services | `solve --diagnose [--rational-relax]` (SNF integer obstructions, Farkas IIS, Hensel local obstructions), `plan-obs --from-trace --predict`, `plan-obs --interpretation --adaptive` |
| **Arbitrary-length operation safety & TLA+ round-trip QA** | Unit tests only sample short traces; standalone TLA+ specs drift from real code | `verify --all-words` -> if `guarded_operation_requires_model_check`, `tla export` -> TLC -> `tla ingest` -> `plan-obs --test-cases --from-tla` |
| **Observation drift convergence & diff-scoped QA** | Different LLM reads can flip verdicts on ambiguous semantic slots; full test suites are expensive | `static_analysis` + `cross_origin_overwrite_blocked` guard -> `--candidate` -> 1-round `triage` MUS resolution; `plan-obs --test-cases --from-diff` |

## 2. Six Concrete Advanced Patterns

### Pattern A: Block Naive Local Fixes Before Editing Code (`--why-not` -> `solve`)
When multiple architectural invariants couple parameters across services or files (e.g., gateway end-to-end deadline + auth SLA cap + DB query-timeout safety band in `uc11-coupled-borromean-repair`):
1. Run `archsig verify --snapshot v1 -H` to collect all active violations at once.
2. Before editing code with an intuitive local fix, test it with `archsig solve --change <Law.chg> --snapshot v1 --why-not t1.auth_ms=210,t1.db_ms=40 -H`. ArchSig reports every violated `fix`, `allow`, `goal`, and `invariant` without short-circuiting.
3. Synthesize a zero-regression joint patch via `archsig solve --change <Law.chg> --snapshot v1` (or `--optimize scope,cost`, followed by `solve --from <pareto_handle>#0` to materialize a concrete patch), verify it with `verify --on <h>#0`, and optionally materialize it as a non-polluting `proposed` snapshot via `record --on <h>#0 --snapshot cand_0`.

### Pattern B: Catch Higher-Order (3+ Branch) Semantic Merge Conflicts
When 3 or more concurrent PRs modify disjoint files or fields (`git merge` reports 0 conflicts and every 2-PR pair passes):
1. Represent each PR's intended change as a `solve` handle (`h1#0`, `h2#0`, `h3#0`) over a shared baseline snapshot.
2. Run `archsig compose --merge h1#0 h2#0 h3#0 --law-module <GlobalLaw>` to detect higher-order global violations (`merged_invariant_violated`, exit `1`).
3. Use `--law-module <SharedBaseLaw>` when validating partial compatibility against a shared base contract while keeping PR-specific target laws isolated.

### Pattern C: Cross-Layer Production Hardening (IaC + Config + App Code)
ArchSig works best as a **continuous production hardening and cross-boundary compliance gate** that explicitly distinguishes intentional framework development defaults from production requirements:
1. Anchor Terraform (`*.tf`), Kubernetes YAML, Dockerfiles, and application code (`*.ts`, `*.py`, `*.go`, `*.rs`) under one schema (`uc12-cross-domain-hardening`), or start from the bundled `profile-production-hardening` asset separating blocking `invariant required` checks from advisory `invariant optional` checks (`verify --include-optional`).
2. Keep separate Law modules for production hardening profiles vs. experimental/roadmap comparisons so `--law-module` scopes checks cleanly.
3. Combine `plan-obs --test-cases` with `plan-obs --coverage --expose <Law.pub>` to find `fiber_unseparated` test blind spots, and use `git diff -U0 | archsig diff --impact --changed-diff -` -> `plan-obs --test-cases --from-diff <h_dif>` in PR CI to compress QA test specifications to only impacted laws at line-hunk precision.

### Pattern D: Choose Extensible Architectures and Safe Staged Migrations Before Coding
1. **Future-requirement resilience**: Run `solve --change <Law.chg> --future-req <Roadmap.req> --req-dir k=v --compare-law <AltLaw>` to compare tangent-direction survival (`lost_tangent_count`) across candidate architectures before implementing either one.
2. **Boundary-preserving internal swaps**: Run `compose --internal-replace --expose <Law.pub> --before-law <Before> --after-law <After>` to confirm an internal engine refactor preserves every exposed guarantee.
3. **Zero-downtime cutovers**: Model `phase`, `step`, `max_concurrent_changes`, and `max_temporary_bridges` in a `migration` block and run `compose --migrate <Law.mig> --max-steps N` to mathematically reject risky 1-step direct switches and enumerate optimal multi-step paths.

### Pattern E: Prove Impossibility Instead of Guessing Fixes
1. **Integer-only obstructions**: On `Z` fields (shards, seats, cents, retry counts), run `solve --change <Law.chg> --diagnose` (and optionally `--rational-relax` for explicit side-by-side comparison). ArchSig proves integer infeasibility (prime-power / SNF obstruction) while keeping `verdict: "refuted"` even when a fractional `Q` relaxation exists.
2. **Hensel local obstructions & Farkas certificates**: `--diagnose` surfaces minimal infeasible constraint subsets (IIS) and local congruence obstructions; truly out-of-scope nonlinear cases fail closed as `undetermined` (`exit 2`) rather than guessing.
3. **Black-box trace restoration & adaptive questioning**: Use `plan-obs --from-trace <id> --max-state-dim N --predict <words> --check-minimality` to recover minimal linear state dynamics from I/O logs, and `plan-obs --interpretation <id> --adaptive` to compute minimum-cost decision trees across competing hypotheses.

### Pattern F: Converge Multi-Observer LLM Readings
When different reviewers or LLM personas inspect ambiguous semantic code paths:
1. Record every mechanically extractable fact with `--via static_analysis`. ArchSig enforces `cross_origin_overwrite_blocked` (exit `65`) whenever an `llm_candidate` observation attempts to silently overwrite a `static_analysis` or `human_adopted` definite slot, and rejects duplicate field assignments inside the same `subject`/`update` block (`duplicate_field_assignment`, exit `65`).
2. Record uncertain or disagreeing semantic interpretations with `--candidate --mode proposed --via llm_candidate` (including finite `Text` candidates), or compare independent observer snapshots directly with `archsig triage --compare obs_a obs_b`. Run `archsig triage` to isolate minimal conflict sets (`high_llm_candidate` MUS) and verdict-flipping slots, then promote the human-confirmed choice via `archsig record --map <MAP> --adopt <triage_handle>#<idx> --snapshot v2 --extends v1` (`observed via human_adopted`).

## 3. Production Modeling & Scaling Best Practices

1. **One `subject` per file or component for pinpoint audit locations**: Splitting subjects by file/class ensures `findings[].locations` points directly to the offending source file and 1-based line range rather than aggregating many files under one anchor.
2. **Assign a low-churn file to the snapshot base origin**: In `snapshot current by o_base`, avoid assigning a frequently edited feature file as `o_base`—editing `o_base` marks the whole snapshot origin impacted and causes `plan-obs --test-cases --from-diff` to fan out to all laws. Anchor `o_base` to a low-churn manifest or root entrypoint file (`config/manifest.yaml`, `package.json`, `Cargo.toml`) and attach per-file origins (`subject x: T by o_file`) to individual subjects.
3. **Lift outer quantifiers to parameters on large nested `forall`s**: On large repositories (hundreds to thousands of entities), prefer:
   ```text
   invariant required check(s: System, m: Owned<Module, s>) {
     forall d in owned<Dependency>(s). ...
   }
   ```
   over doubly nested `forall m in owned<Module>(s). forall d in owned<Dependency>(s). ...` inside a 1-parameter invariant. Parameter-lifted invariants evaluate per-tuple independently, avoid per-expression step limits, and scale cleanly across `--jobs N` while remaining 100% SHA-256 byte-deterministic.
4. **Pair `--limit max_enum_points` with `--jobs N` for large models**: The default `max_enum_points` is `256`. On workspaces with >256 subjects or nested quantifiers, pass `--limit max_enum_points=4096 --jobs 4` (or persist `limit max_enum_points = 4096;` in `archsig.workspace`).
5. **Separate production, roadmap, and guarded-operation Law modules**: Keep production invariants, alternative comparison laws, and numeric-guarded operations in distinct `law` modules (or workspaces) and scope commands explicitly with `--law-module <Mod>` so `compose --merge` and `plan-obs --op-graph` never mix unrelated declarations.
6. **Prime post-state slots inside `change` `goal`/`invertible` and repair multi-subject violations cleanly**: Always write `x.f'` (primed) in `goal` to constrain post-change values (`x.f` constrains pre-change state; `solve` flags this with `goal_references_pre_state_of_allowed_slot`). When multiple independent subjects violate an invariant simultaneously, pass `--each-violating` to synthesize a single composed repair handle (or follow the emitted `--bind p=@snap/subj --target ...` `next_actions` on `out_of_scope_subject_violations`).
7. **Automate pure line shifts in CI and keep `stale_content` fail-closed**: Run `archsig status --freshness` -> `archsig lock --relocate` (for pure line shifts) -> `git diff -U0 | archsig diff --impact --changed-diff -` -> `archsig verify --from-diff <h_dif> --locked`. Never run bare `archsig lock --rehash` without `--anchor`.
