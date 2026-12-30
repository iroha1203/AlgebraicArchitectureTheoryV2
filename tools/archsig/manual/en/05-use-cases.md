# Chapter 5: Practical Use Cases (All 13 Scenarios)

[<- Chapter 4: Inputs & Outputs](04-inputs-and-outputs.md) | [Back to Contents](README.md) | [Next: CLI Reference ->](06-cli-and-queries.md)

These 13 playbooks are organized into **three progressive stages**, taking you from everyday development basics (spec compliance, layered dependencies, PR diff impact, conflict triage) through repair/QA/cross-domain checks into advanced architectural computation (coupled non-regression repair, 3-branch PR merging, staged rollouts, and TLA+ bridging). The bundled [verify-assets.sh](../../skills/_shared/scripts/verify-assets.sh) script reproduces all bundled assets (UC-1..UC-12 and `profile-production-hardening`) end-to-end. For detailed diagnostic codes and production scaling tips, see [Chapter 7](07-troubleshooting.md).

## Quick Scenario Lookup

### Stage 1: Everyday Development Basics (Specs, Layers, PR Diffs, Triage)

| # | Engineering Problem / Goal | Scenario | Primary Commands | Recommended SKILL |
| ---: | --- | --- | --- | --- |
| 1 | Check whether code complies with specs, preconditions, or design conventions | [Scenario 1](#scenario-1-verify-code-against-specs-and-business-rules) | `record`, `verify` | `archsig-spec-check` |
| 2 | Enforce layered architecture, ownership, dependency edges, and fanout caps | [Scenario 2](#scenario-2-enforce-layered-architecture-dependencies-and-fanout-caps) | `verify`, `solve` | `archsig-spec-check` / `archsig-design-explore` |
| 5 | Pinpoint impacted rules after code edits and verify internal refactoring | [Scenario 5](#scenario-5-pinpoint-impact-after-code-edits-and-verify-internal-refactoring) | `status`, `lock`, `diff --impact --changed-diff -`, `verify --from-diff`, `compose --internal-replace` | `archsig-diff-check` |
| 6 | Prioritize and converge conflicts across static analysis, LLM readings, multiple observers, and specs | [Scenario 6](#scenario-6-prioritize-conflicts-across-static-analysis-llm-readings-and-specs) | `record --candidate`, `triage`, `triage --compare`, `record --adopt`, `diff` | `archsig-spec-check` |

### Stage 2: Repair, Quality Assurance (QA), Cross-Domain & Incremental Verification

| # | Engineering Problem / Goal | Scenario | Primary Commands | Recommended SKILL |
| ---: | --- | --- | --- | --- |
| 3 | Find safe repair candidates and minimize edit scope and cost (including multi-subject independent repair) | [Scenario 3](#scenario-3-find-safe-repair-candidates-and-minimize-edit-scope-and-cost) | `solve`, `solve --each-violating`, `solve --optimize`, `solve --from`, `explain`, `verify --on` | `archsig-design-explore` |
| 13 | Enforce cross-layer Terraform + K8s YAML + app hardening (blocking vs. advisory), close QA blind spots, compress PR tests, and block cross-origin overwrites | [Scenario 13](#scenario-13-cross-domain-iac--app-hardening-and-diff-scoped-qa-test-compression) | `verify --include-optional`, `plan-obs --coverage`, `diff --impact --changed-diff -`, `plan-obs --test-cases --from-diff` | `archsig-spec-check` / `archsig-test-design` |
| 7 | Verify incrementally without reading everything; check arbitrary-length ops or local fixability | [Scenario 7](#scenario-7-verify-incrementally-and-check-repeated-operations-or-local-fixability) | `verify`, `verify --all-words`, `verify --closed-scope`, `plan-obs` | `archsig-spec-check` / `archsig-observe` |
| 9 | Enforce consistency and ID equivalence across polyglot microservices | [Scenario 9](#scenario-9-enforce-consistency-and-id-equivalence-across-polyglot-services) | `verify`, `triage --aliases` | `archsig-observe` |

### Stage 3: Advanced Architectural Computation (Coupled Repair, Higher-Order Merge, Future Resilience, Rollouts, TLA+)

| # | Engineering Problem / Goal | Scenario | Primary Commands | Recommended SKILL |
| ---: | --- | --- | --- | --- |
| 12 | Block naive local fixes before coding, catch 3-branch higher-order PR conflicts, and prove integer-only impossibility | [Scenario 12](#scenario-12-coupled-constraint-non-regression-repair-3-branch-higher-order-pr-merge-and-integer-impossibility) | `solve --why-not`, `solve`, `compose --merge --law-module`, `solve --diagnose --rational-relax` | `archsig-design-explore` / `archsig-diff-check` |
| 4 | Diagnose rejected edits and compare competing designs against future requirements before coding | [Scenario 4](#scenario-4-diagnose-rejected-edits-and-compare-designs-for-future-requirements) | `solve --why-not`, `solve --diagnose`, `solve --future-req --compare-law` | `archsig-design-explore` |
| 10 | Merge concurrent PRs/team models and reject risky 1-step cutovers with staged rollouts | [Scenario 10](#scenario-10-merge-team-models-and-concurrent-prs-and-plan-staged-rollouts) | `compose` (`--assemble`/`--merge`/`--visibility`/`--migrate`/`--compare-reading`) | `archsig-design-explore` / `archsig-observe` |
| 8 | Disambiguate legacy code with minimal effort, restore dynamics from traces, and catch integer pitfalls | [Scenario 8](#scenario-8-disambiguate-legacy-code-with-minimal-effort-and-catch-integer-pitfalls) | `plan-obs --interpretation --adaptive`, `plan-obs --from-trace`, `solve` | `archsig-observe` |
| 11 | Model-check concurrent deadlocks and liveness with TLA+ (TLC) and auto-derive regression tests | [Scenario 11](#scenario-11-model-check-concurrency-and-deadlocks-with-tla-tlc) | `tla export`, `tla ingest`, `plan-obs --test-cases --from-tla` | `archsig-observe` / `archsig-test-design` |

---

## Scenario 1: Verify Code Against Specs and Business Rules

- **When to use**: You want to confirm that specifications and design conventions (API auth preconditions, state-transition guards, service configuration caps, or domain limits) actually hold in code—without false positives on cases where a rule's precondition does not apply (the bundled minimal syntax fixture `uc1-basic-rules` uses an `Invoice` cap/consistency rule to illustrate the basic commands).
- **Assets**: `skills/_shared/assets/uc1-basic-rules/`
- **How it works**:
  1. Record observed code facts with `archsig record` (single call or atomic `--batch <FILE|->`). Source line anchors and `archsig.lock` are managed automatically:
     ```sh
     archsig record --map maps/billing.archmap --snapshot v1 \
       --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 \
       --subject inv_ok:Invoice --set ...
     ```
  2. Run `archsig verify --snapshot v1 -H`. Passing snapshots return `established` (exit `0`), while entries excluded by a `when` precondition are cleanly marked `not_applicable`.
  3. Recording an over-cap violation in `v2` and running `archsig verify --snapshot v2` returns `refuted` (exit `1`) with 1-based source file line ranges in `findings[].locations`.

## Scenario 2: Enforce Layered Architecture, Dependencies, and Fanout Caps

- **When to use**: You want to enforce structural rules across an `Api` -> `App` -> `Domain` -> `Infra` codebase—forbidding `Domain -> Infra` dependencies, capping module fan-out per layer, requiring capability tags, and computing minimal limit adjustments when a cap is exceeded.
- **Assets**: `skills/_shared/assets/uc10-layered-architecture/`
- **How it works**:
  1. **Model the structure**: Define layers (`data Layer`), ownership (`Owned<Module, self>`), back-references (`Ref<System>`), directed edges (`arrow Dependency`), and sets/maps (`Set<Text>`, `Map<Layer, Z>`) in `schemas/layered.atoms`, and write the ordering and fan-out rules with `match`, `forall`, and `exists` in `laws/layered.law`.
  2. **Verify a clean snapshot**: `archsig verify --snapshot v1` returns `established` (exit `0`).
  3. **Catch forbidden dependencies**: `archsig verify --snapshot v2_bad_edge` returns `refuted` (exit `1`), pointing to `LayerRules.layered_integrity` with 1-based source locations on the offending dependency edge.
  4. **Find a minimal cap adjustment**: `archsig solve --change LayerRules.bump_limit --snapshot v3_limit_over` returns `established` (exit `0`) with a concrete `Module.limit` update while keeping `layer` and `host` fixed.

## Scenario 3: Find Safe Repair Candidates and Minimize Edit Scope and Cost

- **When to use**: A rule is violated, only specific fields/parameters may be changed, and you want to compare concrete fixes that preserve all existing rules and pick the smallest or lowest-cost edit before touching code—or synthesize a single composed repair handle when multiple independent subjects violate an invariant simultaneously.
- **Assets**: `skills/_shared/assets/uc3-solve-optimize-future/`
- **How it works**:
  1. **Synthesize repair candidates**: `archsig solve --change Rules.fix_pair --snapshot v0` returns indexed candidates `h_...#0, #1, ...` (ranking minimal-delta candidates first, and supporting mixed `Bool`/enum + `Z`/`Q`/`Fp` parameters and nonlinear constraints).
  2. **Inspect reasoning and re-verify before editing**: Check candidate assignments with `archsig show h#0`, inspect observed facts and applicability with `archsig explain h -H`, and re-verify against the original rules via `archsig verify --on h#0`.
  3. **Minimize edit scope/cost and materialize a patch**: `archsig solve --change Rules.fix_pair --snapshot v0 --optimize scope,cost` computes inclusion-minimal edit scopes and Pareto-optimal tradeoffs; chain `archsig solve --from <pareto>#0` to materialize a concrete patch from a chosen Pareto point.
  4. **Repair multiple independent violating subjects in one pass**: For a single-subject `change` when several subjects violate an invariant simultaneously, pass `--each-violating`. ArchSig automatically extracts the violating subjects, solves each independently (deterministically in parallel with `--jobs`), merges the disjoint patches, and re-evaluates all target invariants on the full snapshot (failing closed if coupled invariants or unfixable subjects remain):
     ```sh
     archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H
     ```

## Scenario 4: Diagnose Rejected Edits and Compare Designs for Future Requirements

- **When to use**: Your proposed edit was rejected and you want to know every constraint it violates; or you suspect no fix exists under the current design; or you want to compare how well two design options hold up against an upcoming requirement change (such as a new tax rule).
- **Assets**: `skills/_shared/assets/uc3-solve-optimize-future/`
- **How it works**:
  1. **Check why a specific edit idea is rejected**: `archsig solve --change Rules.fix_pair --snapshot v0 --why-not s.slot=val` reports every violated `fix`, `allow`, `goal`, and `invariant` constraint without short-circuiting (`=missing` can also be passed to test missing slots).
  2. **Diagnose impossible constraints and fragile rule overlaps**: `archsig solve --change Rules.unsat_chg --snapshot v0 --diagnose` returns machine-checked proof of unsatisfiability and the minimal conflicting rules—and warns when overlapping rules are redundant/fragile even if a solution exists.
  3. **Compare resilience to upcoming requirements**: `archsig solve --change Rules.fix_pair --snapshot v0 --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` compares how cleanly the current design (`Rules`) versus an alternative (`AltRules`) accommodates a planned requirement change.

## Scenario 5: Pinpoint Impact After Code Edits and Verify Internal Refactoring

- **When to use**: Source files changed during refactoring or feature work. You want to see which observations went stale and which design rules are actually affected, compare before/after verdicts, and verify that swapping an internal implementation behind a fixed API preserves behavior.
- **Assets**: `skills/_shared/assets/uc4-freshness-diff-replace/`
- **How it works**:
  1. **Detect drift**: `archsig status --freshness` distinguishes pure line shifts (`line_shifted`) from edited code (`stale_content`) and exits `1`. Plain `archsig lock` refuses to overwrite drifted digests silently.
  2. **Auto-track pure line shifts**: `archsig lock --relocate` atomically updates moved line ranges across `.archmap` and `archsig.lock`.
  3. **Narrow impact at unified-diff hunk precision, verify incrementally, and diff before/after**: Pipe `git diff -U0` into `diff --impact --changed-diff -` to extract only the design rule declarations whose anchored line ranges overlap changed hunks (edits outside anchored ranges do not fan out to unrelated laws and are classified under `unmodeled_changed_path`). Chain `verify --from-diff <h_dif>` to re-verify only those impacted declarations, then after recording the updated snapshot run `archsig diff v0 v1 [--snf-reuse]` to inspect fixes (`invariant_fixed`) and regressions (`invariant_regression`):
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     archsig verify --from-diff <h_dif> [--baseline <h_ver_base>] -H
     ```
     > On small workspaces with only lightweight scalar invariants, full `verify` is already fast enough that baseline-loading overhead can dominate `verify --from-diff`. Incremental verification delivers its biggest speedups on heavy pairwise/quantified models and on diff-scoped QA test compression (`plan-obs --test-cases --from-diff`).
  4. **Verify boundary-preserving internal swaps**: `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` checks whether replacing an internal implementation preserves all exposed guarantees.

## Scenario 6: Prioritize Conflicts Across Static Analysis, LLM Readings, and Specs

- **When to use**: Compiler/linter facts, LLM code readings, and written specifications disagree—or multiple reviewers / independent LLM observers (security auditor, architect, QA) produce divergent verdicts on ambiguous semantic slots. You want a ranked checklist of the minimal disagreements and a safe path to promote the human-confirmed resolution.
- **Assets**: `skills/_shared/assets/uc5-triage-conflicts/`
- **How it works**:
  1. **Record tentative or disputed readings separately**: Capture tentative readings (including numeric, `Bool`, finite enum, and finite `Text` candidates) with `--candidate`, keeping `static_analysis` and `llm_candidate` strictly separated:
     ```sh
     archsig record --map maps/cfg.archmap --snapshot v1 --candidate \
       --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 \
       --set o1.discount=10
     ```
  2. **Triage single-snapshot conflicts or compare multi-observer snapshots**:
     - Single-snapshot conflicts: Run `archsig triage --snapshot v1` to extract minimal conflict sets (MUS) and rank what to inspect first (`high_llm_candidate` at the top, with 1-based source locations).
     - Multi-observer comparison: Run `archsig triage --compare obs_auditor obs_architect obs_qa` to compare slot values, provenance, and `verify` verdicts across snapshots. When observers agree, ArchSig returns `established` (exit `0`); when they diverge, it prioritizes verdict-flipping slots first and proposes adoption candidates (including majority options for 3+ observers):
     ```sh
     archsig triage --compare obs_auditor obs_architect obs_qa -H
     ```
  3. **Promote the human-confirmed choice to `human_adopted` and diff**: After inspecting the cited lines and operational boundary (e.g., direct HTTP vs. TLS proxy), promote the confirmed candidate with `record --adopt` into `observed via human_adopted` (automatically clearing competing candidates on that slot) and verify resolution with `diff`:
     ```sh
     archsig record --map maps/cfg.archmap --adopt <h_tri>#0 \
       --snapshot v2 --extends v1 --origin human_adjudicated
     archsig diff v1 v2 -H
     ```
     (`record --remove candidate` is also available when removing a single disputed candidate directly.)

## Scenario 7: Verify Incrementally and Check Repeated Operations or Local Fixability

- **When to use**: A repository is too large to read upfront. You want immediate answers from what is already known, a minimal list of what to read next, assurance that repeated state updates stay safe, and a check on whether a fix is possible locally without changing a public API.
- **Assets**: `skills/_shared/assets/uc2-partial-safety-closed/`
- **How it works**:
  1. **Verify what is known and find the minimal next reads**: Running `archsig verify --snapshot v_miss` with missing values never guesses `0`/`false`—it returns `undetermined` (exit `2`) with `missing_slots[]`. Chain `archsig plan-obs --from <handle>` to see the minimal observations needed next.
  2. **Isolate conflicting hypotheses**: When unverified candidates disagree (`v_part`), ArchSig automatically extracts the minimal conflicting subset (MUS).
  3. **Check safety under repeated operations**: `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` checks whether arbitrary sequences of updates preserve the rule—returning the safe operating region or the shortest failing sequence (supports unguarded and finite-control `Bool`/finite `data`/`Option`/tuple guarded transitions).
  4. **Check whether a local-only fix is possible**: `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` determines whether a bug can be repaired locally without changing the exposed interface, or proves it impossible with source locations.

## Scenario 8: Disambiguate Legacy Code with Minimal Effort and Catch Integer Pitfalls

- **When to use**: You are dealing with under-documented legacy code that admits multiple interpretations, a black-box component observed only via I/O traces, or integer-only fields (counts, cents, step sizes) where a fractional fix would be invalid in production.
- **Assets**: `skills/_shared/assets/uc9-plan-obs-trace-int/`
- **How it works**:
  1. **Plan minimal checks to narrow down interpretations**: `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` produces a cost-ordered observation plan and adaptive decision tree. If zero branches match observations, it returns `empty_interpretation_fiber` (`undetermined`) instead of falsely reporting universal truth.
  2. **Reconstruct a minimal model from traces**: `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` reconstructs the smallest linear state model consistent with recorded I/O traces (and `--compare` finds the shortest input distinguishing two models).
  3. **Catch integer-only unsatisfiability**: `archsig solve --change CellZR.fix_z --target CellZR.odd_z` (e.g., `2 * z == 1` over `Z`) refuses to return a fractional `Q` value and reports `refuted` with machine-checked evidence.

## Scenario 9: Enforce Consistency and ID Equivalence Across Polyglot Services

- **When to use**: Your system spans Go, TypeScript, and Rust services where language-specific linters cannot check cross-service contracts—and you need to decide whether two service-local IDs or entities can safely be treated as aliases.
- **Assets**: `skills/_shared/assets/uc7-multilang-aliases/`
- **How it works**:
  1. **Verify uniformly across languages**: Anchoring `.go`, `.ts`, and `.rs` files into one shared schema (`.atoms`) lets `archsig verify` produce identical verdicts regardless of implementation language.
  2. **Test alias equivalence**: Record `candidate alias u1 == b1` and run `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias`. If `when`-guards or observable behavior diverge, ArchSig rejects the merge (`refuted`) with a separating counterexample and normalization diagnostics.

## Scenario 10: Merge Team Models and Concurrent PRs, and Plan Staged Rollouts

- **When to use**: Separate teams own different subsystems, multiple PRs are in flight concurrently, or you need a zero-downtime staged migration. You want to check merge compatibility, find missing shared interface fields, plan step-bounded rollouts, and catch mismatches between coarse specs and fine implementations.
- **Assets**: `skills/_shared/assets/uc6-compose-migrate/`
- **How it works**:
  1. **Assemble subsystem models**: `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` joins per-team snapshots into one model.
  2. **Check concurrent PR merges**: `archsig compose --merge <h1#0> <h2#0>` verifies whether independent repair handles merge cleanly without breaking invariants (supports 3+ PRs and reversible failover/symmetry protocols).
  3. **Find missing interface visibility**: `archsig compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv` detects false-match counterexamples and computes the minimal additional fields to expose.
  4. **Plan staged rollouts**: `archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2` finds valid migration paths within concurrency and bridge budgets, while also detecting global consistency obstructions that finite prefixes miss.
  5. **Compare coarse specs vs. fine implementations**: `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` catches guard overlaps or behavioral leaks introduced when abstracting or quantizing rules.

## Scenario 11: Model-Check Concurrency and Deadlocks with TLA+ (TLC)

- **When to use**: Concurrent workers or numeric-guarded state transitions can deadlock or violate invariants under specific interleavings, and you want TLC model checking without maintaining a hand-written TLA+ spec separately from code.
- **Assets**: `skills/_shared/assets/uc8-tla-bridge/`
- **How it works**:
  1. **Automatic handoff detection**: Running `archsig verify --all-words` on a `when`-guarded `operation` that depends on numeric/unbounded state (e.g., `d >= 1`) returns `guarded_operation_requires_model_check` (exit `2`) and suggests `tla export` (purely finite `Bool`/enum guards are decided directly without TLC).
  2. **Export TLA+ automatically**: `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` generates `.tla`, `.cfg` (deadlock checking enabled by default; disable with `--no-check-deadlock`), and `tla-mapping.json`.
  3. **Ingest TLC results back into ArchSig**: Run TLC, then run `archsig tla ingest --mapping ... --tlc-log ... --map ... --record-entity ClaimSchema.TlcCheckRecord` to bring counterexamples (`refuted`) or bounded passes (`established` with `proof_scope.bounded = true`) back into `.archmap`. When TLC finds a counterexample, chain `archsig plan-obs --test-cases --from-tla <tla_handle> -H` to derive a reproducible regression test specification (`TC-TLA-01`).

## Scenario 12: Coupled-Constraint Non-Regression Repair, 3-Branch Higher-Order PR Merge, and Integer Impossibility

- **When to use**: Fixing one service timeout locally breaks another service's SLA cap; three or more concurrent PRs edit disjoint files and pass both `git merge` and pairwise checks yet break a shared connection-pool budget when combined; or an integer-only cluster shard requirement has a fractional solution but no valid integer repair.
- **Assets**: `skills/_shared/assets/uc11-coupled-borromean-repair/`
- **How it works**:
  1. **Block naive local fixes before touching code**: After `archsig verify --snapshot v1_bug --law-module TimeoutPolicy -H` surfaces coupled violations (`deadline_budget`, `db_pool_band`), test an intuitive local edit with `--why-not`:
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy \
       --why-not t1.auth_ms=210,t1.db_ms=40 -H
     ```
     ArchSig exits `1` and reports both the newly broken `auth_sla_cap` and the still-broken `db_pool_band` without short-circuiting.
  2. **Synthesize and verify a zero-regression joint patch**:
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy -H
     archsig verify --on <h_sol>#0 --law-module TimeoutPolicy -H
     ```
     ArchSig returns valid joint candidates (`auth_ms=190, db_ms=60`, `195, 55`, `200, 50`) and re-verifies zero regressions before any source edit.
  3. **Catch 3-branch higher-order (Borromean) semantic merge conflicts**: Given three independent PR handles (`h1#0`, `h2#0`, `h3#0`), any 2-PR merge succeeds while merging all 3 fails immediately on the global cap (and `--law-module` scopes partial compatibility against a shared floor-only contract):
     ```sh
     archsig compose --merge <h1#0> <h2#0> --law-module PoolBudgetPolicy -H           # exit 0
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolBudgetPolicy -H   # exit 1 (merged_invariant_violated)
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolFloorsOnly -H     # exit 0 (scoped base merge)
     ```
  4. **Prove integer-only impossibility cleanly**: Splitting 5 shards evenly over `Z` returns `refuted` (exit `1`) with an exact prime-power/SNF obstruction (`mod 4` unsolvable) while separating the fractional reference (`dp=-1/2, dr=1/2`):
     ```sh
     archsig solve --change ShardPolicy.rebalance_shards --snapshot v1_bug \
       --law-module ShardPolicy --diagnose --rational-relax -H
     ```

## Scenario 13: Cross-Domain IaC + App Hardening and Diff-Scoped QA Test Compression

- **When to use**: You want one unified Law to audit production security hardening across Terraform (`infra/storage.tf`), Kubernetes YAML (`deploy/app.yaml`), and TypeScript middleware (`src/session.ts`), separate blocking requirements from advisory checks, uncover test blind spots, compress PR QA test specs to impacted rules only, and protect deterministic `static_analysis` facts from conflicting LLM overwrites.
- **Assets**: `skills/_shared/assets/uc12-cross-domain-hardening/` (cross-domain hardening & QA compression), `skills/_shared/assets/profile-production-hardening/` (blocking vs. advisory hardening starter)
- **How it works**:
  1. **Audit non-code and polyglot files while separating blocking vs. advisory checks**: On `uc12-cross-domain-hardening`, `archsig verify --snapshot v1_dev_defaults -H` reports hardening gaps across all three files with exact 1-based source anchors (`infra/storage.tf`, `deploy/app.yaml`, `src/session.ts`), while `v2_hardened` returns exit `0`. With `profile-production-hardening`, separate mandatory gates (`invariant required`) from recommended/framework dev-default checks (`invariant optional`), initialize `archsig.lock` with `archsig lock`, and run `verify --include-optional --locked` to surface optional gaps as non-blocking `warning` findings while preserving exit `0` whenever all required invariants hold:
     ```sh
     archsig lock
     archsig verify --snapshot v_dev_defaults --include-optional --locked -H
     ```
     > Production hardening profiles are built for continuous compliance auditing of gaps between your production security baseline and framework development defaults or semantic pitfalls (such as coercing `"false"` to `true`)—not as a replacement for upstream CVE fuzzers.
  2. **Derive Law-driven QA specs and expose coverage blind spots**:
     ```sh
     archsig plan-obs --test-cases --snapshot v2_hardened -H
     archsig plan-obs --coverage --snapshot v2_hardened --expose HardeningLaw.session_surface -H
     ```
     `--coverage` flags `fiber_unseparated` pairs hidden by missing exposed observations and recommends minimal additions (`web_sess.cookie_samesite`, `web_sess.cors_wildcard`).
  3. **Compress PR QA test specs to impacted laws at hunk precision**: Anchor the snapshot base origin to a low-churn manifest (`config/manifest.yaml`) and pipe `git diff -U0` into `diff --impact --changed-diff -` so edits outside anchored line ranges do not fan out; editing `src/session.ts` narrows `plan-obs --test-cases --from-diff` strictly to the 11 session-related test cases:
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     # Path-based scoping is also supported: archsig diff --impact --changed src/session.ts
     archsig plan-obs --test-cases --from-diff <h_dif> --snapshot v2_hardened -H
     ```
  4. **Guard against cross-origin observation drift**: Attempting to overwrite a `static_analysis` slot with a conflicting `llm_candidate` value fails closed with exit `65` (`cross_origin_overwrite_blocked`) and guides you to `--candidate` + `archsig triage` (or multi-observer `triage --compare` -> `record --adopt`).
