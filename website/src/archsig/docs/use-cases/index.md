---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Use Cases — ArchSig v0.6.1"
heading: "Practical Use Cases (All 13 Scenarios)"
eyebrow: "DOCS // USE CASES"
description: "Thirteen end-to-end engineering playbooks for ArchSig v0.6.1: spec checks, layered architecture, diff impact, multi-observer triage, Law-driven QA, cross-domain hardening, coupled repair, 3-branch PR merges, staged rollouts, and TLA+."
order: 213
llmsLabel: "ArchSig Docs: Practical Use Cases (EN)"
---

> **What you will learn**: This page walks through all 13 engineering playbooks organized into **three progressive stages**—from everyday spec checks, layered architecture, PR diffs, and conflict triage, through safe repair, Law-driven QA, and cross-domain hardening, into coupled non-regression repair, 3-branch PR merging, staged rollouts, and TLA+ model checking—reusing one shared set of Laws.

Pick a scenario from the three progressive stages below to jump straight to the workflow you need (each row links directly to the numbered playbook below). To run all 37 bundled verification checks locally in one command, see [Quick Start](../../quickstart/); for picking an AI agent SKILL, see [Bundled SKILLs](../../skills/); for diagnostic codes and scaling tips, see [Troubleshooting](../troubleshooting/).

## Quick Scenario Lookup

### Stage 1: Everyday Development Basics (Specs, Layers, PR Diffs, Triage)

| Playbook | Engineering Problem / Goal | Primary Commands | Recommended SKILL |
| --- | --- | --- | --- |
| [Scenario 1](#scenario-1-verify-code-against-specs-and-business-rules) | Check whether observed code facts follow specs, preconditions, or design conventions | `record`, `verify` | `archsig-spec-check` |
| [Scenario 2](#scenario-2-enforce-layered-architecture-dependencies-and-fanout-caps) | Enforce layered architecture, ownership, dependency edges, and fanout caps | `verify`, `solve` | `archsig-spec-check` / `archsig-design-explore` |
| [Scenario 5](#scenario-5-pinpoint-impact-after-code-edits-and-verify-internal-refactoring) | Pinpoint impacted rules after code edits and verify internal refactoring | `status`, `lock`, `diff --impact --changed-diff -`, `verify --from-diff`, `compose --internal-replace` | `archsig-diff-check` |
| [Scenario 6](#scenario-6-prioritize-conflicts-across-static-analysis-llm-readings-and-specs) | Prioritize and converge conflicts across static analysis, LLM readings, multiple observers, and specs | `record --candidate`, `triage`, `triage --compare`, `record --adopt`, `diff` | `archsig-spec-check` |

### Stage 2: Repair, Quality Assurance (QA), Cross-Domain & Incremental Verification

| Playbook | Engineering Problem / Goal | Primary Commands | Recommended SKILL |
| --- | --- | --- | --- |
| [Scenario 3](#scenario-3-find-safe-repair-candidates-and-minimize-edit-scope-and-cost) | Find safe repair candidates and minimize edit scope and cost (including multi-subject independent repair) | `solve`, `solve --each-violating`, `solve --optimize`, `solve --from`, `explain`, `verify --on` | `archsig-design-explore` |
| [Scenario 13](#scenario-13-cross-domain-iac-app-hardening-and-diff-scoped-qa-test-compression) | Enforce cross-layer Terraform + K8s YAML + app hardening (blocking vs. advisory), close QA blind spots, compress PR tests, and block cross-origin overwrites | `verify --include-optional`, `plan-obs --coverage`, `diff --impact --changed-diff -`, `plan-obs --test-cases --from-diff` | `archsig-spec-check` / `archsig-test-design` |
| [Scenario 7](#scenario-7-verify-incrementally-and-check-repeated-operations-or-local-fixability) | Verify incrementally without reading everything; check repeated ops or local fixability | `verify`, `verify --all-words`, `verify --closed-scope`, `plan-obs` | `archsig-spec-check` / `archsig-observe` |
| [Scenario 9](#scenario-9-enforce-consistency-and-id-equivalence-across-polyglot-services) | Enforce consistency and ID equivalence across polyglot microservices | `verify`, `triage --aliases` | `archsig-observe` |

### Stage 3: Advanced Architectural Computation (Coupled Repair, Higher-Order Merge, Future Resilience, Rollouts, TLA+)

| Playbook | Engineering Problem / Goal | Primary Commands | Recommended SKILL |
| --- | --- | --- | --- |
| [Scenario 12](#scenario-12-coupled-constraint-non-regression-repair-3-branch-higher-order-pr-merge-and-integer-impossibility) | Block naive local fixes before coding, catch 3-branch higher-order PR conflicts, and prove integer-only impossibility | `solve --why-not`, `solve`, `compose --merge --law-module`, `solve --diagnose --rational-relax` | `archsig-design-explore` / `archsig-diff-check` |
| [Scenario 4](#scenario-4-diagnose-rejected-edits-and-compare-designs-for-future-requirements) | Diagnose rejected edits and compare competing designs against future requirements before coding | `solve --why-not`, `solve --diagnose`, `solve --future-req --compare-law` | `archsig-design-explore` |
| [Scenario 10](#scenario-10-merge-team-models-and-concurrent-prs-and-plan-staged-rollouts) | Merge concurrent PRs/team models and reject risky 1-step cutovers with staged rollouts | `compose` (`--assemble` / `--merge` / `--visibility` / `--migrate` / `--compare-reading`) | `archsig-design-explore` / `archsig-observe` |
| [Scenario 8](#scenario-8-disambiguate-legacy-code-with-minimal-effort-and-catch-integer-pitfalls) | Disambiguate legacy code with minimal effort, restore dynamics from traces, and catch integer pitfalls | `plan-obs --interpretation --adaptive`, `plan-obs --from-trace`, `solve` | `archsig-observe` |
| [Scenario 11](#scenario-11-model-check-concurrency-and-deadlocks-with-tla-tlc) | Model-check concurrent deadlocks and liveness with TLA+ (TLC) and auto-derive regression tests | `tla export`, `tla ingest`, `plan-obs --test-cases --from-tla` | `archsig-observe` / `archsig-test-design` |

---

## Scenario 1: Verify Code Against Specs and Business Rules

- **When to use**: You want to confirm that specifications and cross-layer operational policies (API auth preconditions, state-transition guards, Kubernetes × app × DB capacity limits, or TLS/cookie hardening rules) actually hold in code—without false positives when a rule's `when` precondition (such as `when s.env == Env.Prod`) does not apply.
- **How it works**:
  1. Record observed code facts into `.archmap` using `archsig record` (single call or atomic `--batch <FILE|->`). Source line anchors and `archsig.lock` are managed automatically:
     ```sh
     archsig record --map maps/deploy.archmap --snapshot v1 \
       --origin sa_k8s --mode observed --via static_analysis --at deploy/api.yaml:1-6 \
       --subject api_prod:ProdService --set env=Env.Prod --set replicas=8 \
       --set pool_per_replica=15 --set db_max_conns=120 \
       --set tls_enforced=true --set cookie_samesite=SameSite.Strict
     ```
  2. Run `archsig verify --snapshot v1 -H`. Passing snapshots return `established` (exit `0`), while entries excluded by a `when` guard (for example `env = Env.Dev`) are cleanly marked `not_applicable`.
  3. Record a cross-layer violation in `v2` (such as scaling `replicas` so `replicas * pool_per_replica > db_max_conns` or weakening `cookie_samesite`) and run `archsig verify --snapshot v2`. ArchSig returns `refuted` (exit `1`) with 1-based source file line ranges in `findings[].locations`.

## Scenario 2: Enforce Layered Architecture, Dependencies, and Fanout Caps

- **When to use**: You want to enforce structural boundaries in an `Api -> App -> Domain -> Infra` codebase—blocking `Domain -> Infra` edges, capping fanout per layer, requiring capability tags, and computing minimal cap updates when needed.
- **How it works**:
  1. **Model the architecture and record observations**: Declare layers (`data Layer`), ownership (`Owned<Module, self>`), back-references (`Ref<System>`), directed edges (`arrow Dependency`), and `Set<Text>` / `Map<Layer, Z>` in `*.atoms`, write layer order and fanout rules with `match`, `forall`, and `exists` in `*.law`, and record observed modules and edges in `*.archmap`.
  2. **Check a clean baseline**: `archsig verify --snapshot v1` returns `established` (exit `0`).
  3. **Catch forbidden edges**: `archsig verify --snapshot v2_bad_edge` returns `refuted` (exit `1`), citing `LayerRules.layered_integrity` and the exact 1-based lines of the offending dependency.
  4. **Compute a minimal cap adjustment**: `archsig solve --change LayerRules.bump_limit --snapshot v3_limit_over` returns `established` (exit `0`) with a concrete `Module.limit` update while keeping `layer` and `host` fixed.

## Scenario 3: Find Safe Repair Candidates and Minimize Edit Scope and Cost

- **When to use**: A rule is broken, only certain fields are allowed to change, and you want concrete repair options that satisfy every rule—ranked by smallest delta, edit scope, or cost—before touching code, or a single composed repair handle when multiple independent subjects violate an invariant simultaneously.
- **How it works**:
  1. **Generate repair candidates**: `archsig solve --change Rules.fix_pair --snapshot v0` returns indexed candidates `h_...#0, #1, ...` (ranking minimal-delta candidates first, and handling mixed `Bool`/enum + `Z`/`Q`/`Fp` parameters and nonlinear constraints).
  2. **Inspect and re-verify**: View proposed values with `archsig show h#0`, read the full justification with `archsig explain h -H`, and double-check against all original rules with `archsig verify --on h#0`.
  3. **Minimize scope and cost, then materialize a patch**: `archsig solve --change Rules.fix_pair --snapshot v0 --optimize scope,cost` computes inclusion-minimal edit scopes and Pareto-optimal tradeoffs; chain `archsig solve --from <pareto>#0` to materialize a concrete patch from a chosen Pareto point.
  4. **Repair multiple independent violating subjects in one pass**: For a single-subject `change` when several subjects violate an invariant simultaneously, pass `--each-violating`. ArchSig extracts the violating subjects, solves each independently (deterministically in parallel with `--jobs`), merges disjoint patches, and re-evaluates all target invariants on the full snapshot (failing closed if coupled invariants or unfixable subjects remain):
     ```sh
     archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating --jobs 4 -H
     ```

## Scenario 4: Diagnose Rejected Edits and Compare Designs for Future Requirements

- **When to use**: Your proposed fix was rejected and you want every constraint it violates; or you suspect no fix exists at all; or you want to compare two designs against an upcoming requirement change before writing code.
- **How it works**:
  1. **See every reason a fix fails**: `archsig solve --change Rules.fix_pair --snapshot v0 --why-not s.slot=val` lists every violated `fix`, `allow`, `goal`, and `invariant` without stopping at the first error (pass `=missing` to test a missing slot).
  2. **Diagnose impossible constraints and fragile overlaps**: `archsig solve --change Rules.unsat_chg --snapshot v0 --diagnose` returns machine-checked proof of unsatisfiability and the minimal conflicting rules. Even when a solution exists, it warns if overlapping rules are redundant and fragile.
  3. **Compare resilience to future changes**: `archsig solve --change Rules.fix_pair --snapshot v0 --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` compares how cleanly `Rules` and `AltRules` handle an upcoming requirement change.

## Scenario 5: Pinpoint Impact After Code Edits and Verify Internal Refactoring

- **When to use**: You edited or refactored code and want to find stale observations, narrow affected rules at unified-diff hunk precision, compare before/after verdicts, and confirm that an internal swap behind a fixed public API stays safe.
- **How it works**:
  1. **Spot stale anchors**: `archsig status --freshness` separates pure line shifts (`line_shifted`) from edited code (`stale_content`) and exits `1`. Plain `archsig lock` never silently overwrites drifted digests.
  2. **Auto-update pure line shifts**: `archsig lock --relocate` updates moved line numbers across `.archmap` and `archsig.lock` in one atomic step.
  3. **Narrow impact at hunk precision, verify incrementally, and diff snapshots**: Pipe `git diff -U0` into `diff --impact --changed-diff -` to extract only design declarations whose anchored line ranges overlap changed hunks (edits outside anchored ranges stay isolated under `unmodeled_changed_path`). Chain `verify --from-diff <h_dif>` to re-verify only impacted declarations, then after recording the updated snapshot run `archsig diff v0 v1 [--snf-reuse]` to inspect fixes (`invariant_fixed`) and regressions (`invariant_regression`):
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     archsig verify --from-diff <h_dif> [--baseline <h_ver_base>] -H
     ```
     > On small workspaces with lightweight scalar invariants, full `verify` is already fast enough that baseline-loading overhead can match `verify --from-diff`. Incremental verification delivers its biggest gains on heavy pairwise/quantified models and on diff-scoped QA test compression (`plan-obs --test-cases --from-diff`).
  4. **Verify internal refactoring**: `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` checks whether swapping internals preserves every guarantee exposed by the public API.

## Scenario 6: Prioritize Conflicts Across Static Analysis, LLM Readings, and Specs

- **When to use**: Static analyzers, LLM code readings, and written specs disagree—or multiple reviewers / independent LLM observers produce divergent verdicts on ambiguous semantic slots—and you want a ranked checklist and a safe path to promote the human-confirmed resolution.
- **How it works**:
  1. **Record tentative or disputed readings separately**: Capture tentative readings (including numeric, `Bool`, finite enum, and finite `Text` candidates) with `--candidate`, keeping `static_analysis` and `llm_candidate` strictly separated:
     ```sh
     archsig record --map maps/cfg.archmap --snapshot v1 --candidate \
       --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 \
       --set o1.discount=10
     ```
  2. **Triage single-snapshot conflicts or compare multi-observer snapshots**:
     - Single-snapshot conflicts: Run `archsig triage --snapshot v1` to extract minimal conflict sets (MUS) and rank what to inspect first (`high_llm_candidate` at the top, with 1-based line ranges).
     - Multi-observer comparison: Run `archsig triage --compare obs_auditor obs_architect obs_qa` to compare slot values, provenance, and `verify` verdicts across snapshots. Agreement returns `established` (exit `0`); divergence prioritizes verdict-flipping slots first and proposes adoption candidates (including majority options for 3+ observers):
     ```sh
     archsig triage --compare obs_auditor obs_architect obs_qa -H
     ```
  3. **Promote the human-confirmed choice to `human_adopted` and diff**: After checking the cited lines and operational boundary, promote the confirmed candidate with `record --adopt` into `observed via human_adopted` (automatically clearing competing candidates on that slot) and confirm resolution with `diff`:
     ```sh
     archsig record --map maps/cfg.archmap --adopt <h_tri>#0 \
       --snapshot v2 --extends v1 --origin human_adjudicated
     archsig diff v1 v2 -H
     ```
     (`record --remove candidate` is also available to remove a single disputed candidate directly.)

## Scenario 7: Verify Incrementally and Check Repeated Operations or Local Fixability

- **When to use**: A codebase is too big to observe all at once. You want immediate verdicts from what is already recorded, the smallest list of what to observe next, safety checks under repeated operations, and a quick answer on whether a bug can be fixed locally without changing a public API.
- **How it works**:
  1. **Verify what you have and plan next observations**: Running `archsig verify --snapshot v_miss` with missing values returns `undetermined` (exit `2`) and `missing_slots[]`. Pass that handle to `archsig plan-obs --from <handle>` to get the smallest set of fields to observe next.
  2. **Isolate conflicting guesses**: When unverified candidates contradict each other, ArchSig extracts the minimal conflicting subset (MUS) automatically.
  3. **Check repeated operations**: `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` checks whether arbitrary sequences of updates preserve the rule—returning the safe operating region or the shortest failing sequence (for unguarded and finite-control `Bool`/finite `data`/`Option`/tuple guarded transitions).
  4. **Check if a local-only fix exists**: `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` checks whether a bug can be repaired locally without touching the public interface, or proves it impossible with exact source locations.

## Scenario 8: Disambiguate Legacy Code with Minimal Effort and Catch Integer Pitfalls

- **When to use**: Legacy code has unclear specs and multiple possible interpretations, a black-box component is known only from I/O logs, or integer-only fields (counts, cents, step sizes) reject fractional fixes.
- **How it works**:
  1. **Narrow down interpretations with minimal reads**: `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` builds a cost-ordered observation plan and adaptive decision tree. If zero branches match, ArchSig returns `empty_interpretation_fiber` (`undetermined`) instead of falsely reporting a pass.
  2. **Reconstruct a minimal model from traces**: `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` derives the smallest linear state model consistent with recorded I/O traces (`--compare` finds the shortest distinguishing input).
  3. **Catch integer-only dead ends**: `archsig solve --change CellZR.fix_z --target CellZR.odd_z` (for example `2 * z == 1` over `Z`) refuses to sneak in a fractional `Q` answer and returns `refuted` with machine-checked proof.

## Scenario 9: Enforce Consistency and ID Equivalence Across Polyglot Services

- **When to use**: Your system spans Go, TypeScript, and Rust where single-language linters cannot check cross-service rules—and you need to know whether two service-local IDs can safely be merged as aliases.
- **How it works**:
  1. **Verify across languages with one schema**: Record observations anchored to `.go`, `.ts`, and `.rs` files into `.archmap` under the same `.atoms` schema so `archsig verify` enforces one consistent rule set regardless of language.
  2. **Test alias equivalence**: Record `candidate alias u1 == b1` and run `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias`. If `when`-guards or observable behavior diverge, ArchSig rejects the merge (`refuted`) with a separating counterexample and normalization diagnostics.

## Scenario 10: Merge Team Models and Concurrent PRs, and Plan Staged Rollouts

- **When to use**: Different teams maintain separate subsystem models, multiple PRs are open at the same time, or you need a zero-downtime staged migration.
- **How it works**:
  1. **Join team models**: `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` combines subsystem snapshots into one model.
  2. **Check concurrent PR merges**: `archsig compose --merge <h1#0> <h2#0>` checks whether independent repair handles merge cleanly without breaking shared rules (supports 3+ PRs and reversible failover/symmetry protocols).
  3. **Find missing interface fields**: `archsig compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv` finds false-match counterexamples and computes the smallest set of extra fields to expose.
  4. **Plan staged rollouts**: `archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2` finds valid migration paths within concurrency and bridge limits while catching global consistency obstructions that finite prefixes miss.
  5. **Compare coarse specs vs. fine implementations**: `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` catches guard overlaps or behavioral leaks introduced when abstracting or quantizing rules.

## Scenario 11: Model-Check Concurrency and Deadlocks with TLA+ (TLC)

- **When to use**: Concurrent workers or numeric-guarded transitions might deadlock or violate safety/liveness under certain interleavings, and you want TLC model checking without maintaining a separate hand-written TLA+ spec—plus automatic regression test derivation from counterexamples.
- **How it works**:
  1. **Detect the handoff automatically**: Running `archsig verify --all-words` on a `when`-guarded `operation` that depends on numeric/unbounded state (such as `d >= 1`) returns `guarded_operation_requires_model_check` (exit `2`) with a ready-to-run `tla export` suggestion (purely finite `Bool`/enum guards are decided directly without TLC).
  2. **Generate TLA+ files automatically**: `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` writes `.tla`, `.cfg` (deadlock checking on by default; disable with `--no-check-deadlock`), and `tla-mapping.json`.
  3. **Import TLC results back and derive regression tests**: Run TLC, then run `archsig tla ingest --mapping ... --tlc-log ... --map ... --record-entity ClaimSchema.TlcCheckRecord` to bring counterexamples (`refuted`) or bounded passes (`established` with `proof_scope.bounded = true`) back into `.archmap`. When TLC finds a counterexample, chain `archsig plan-obs --test-cases --from-tla <tla_handle> -H` to derive a reproducible regression test specification (`TC-TLA-01`). See [TLA+ Bridge](../tla/) for full details.

## Scenario 12: Coupled-Constraint Non-Regression Repair, 3-Branch Higher-Order PR Merge, and Integer Impossibility

- **When to use**: Adjusting one service timeout breaks a downstream SLA cap; three concurrent PRs pass `git merge` and every pairwise check yet blow a shared resource pool when combined; or an integer-only cluster shard balance has a fractional solution but no valid integer repair.
- **How it works**:
  1. **Test a local tweak before editing code**: When `archsig verify --snapshot v1_bug --law-module TimeoutPolicy -H` flags coupled violations (`deadline_budget`, `db_pool_band`), pass your proposed edit to `--why-not` to see every broken constraint at once:
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy \
       --why-not t1.auth_ms=210,t1.db_ms=40 -H
     ```
     ArchSig exits `1` and lists both the newly broken `auth_sla_cap` and the unresolved `db_pool_band` without short-circuiting.
  2. **Synthesize and verify a joint zero-regression patch**: Run `solve` to compute joint assignments satisfying every coupled rule, then verify zero regressions with `verify --on` before touching source files:
     ```sh
     archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy -H
     archsig verify --on <h_sol>#0 --law-module TimeoutPolicy -H
     ```
  3. **Catch 3-branch higher-order merge conflicts (where every pair passes)**: Given three disjoint PR handles (`h1#0`, `h2#0`, `h3#0`), pairwise merges pass while the 3-way merge fails on the global cap (`merged_invariant_violated`); use `--law-module` to isolate which shared sub-contract still holds:
     ```sh
     archsig compose --merge <h1#0> <h2#0> --law-module PoolBudgetPolicy -H           # exit 0
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolBudgetPolicy -H   # exit 1
     archsig compose --merge <h1#0> <h2#0> <h3#0> --law-module PoolFloorsOnly -H     # exit 0
     ```
  4. **Separate integer impossibility from fractional solutions**: When an odd shard count cannot be split evenly over `Z`, `--diagnose --rational-relax` returns `refuted` (exit `1`) with an exact prime-power/SNF obstruction alongside the separate rational relaxation reference:
     ```sh
     archsig solve --change ShardPolicy.rebalance_shards --snapshot v1_bug \
       --law-module ShardPolicy --diagnose --rational-relax -H
     ```

## Scenario 13: Cross-Domain IaC + App Hardening and Diff-Scoped QA Test Compression

- **When to use**: You want one shared Law to audit production security hardening across Terraform (`infra/storage.tf`), Kubernetes YAML (`deploy/app.yaml`), and TypeScript middleware (`src/session.ts`), separate blocking CI gates from advisory warnings, uncover QA coverage blind spots, compress PR test specs to impacted rules only, and protect `static_analysis` facts from conflicting LLM overwrites.
- **How it works**:
  1. **Audit IaC + app baselines with blocking vs. advisory separation**: Declare mandatory security rules as `invariant required` and recommended/dev-default checks as `invariant optional`. Initialize `archsig.lock` with `archsig lock`, then run `verify --include-optional --locked` so required failures block CI (exit `1`) with exact 1-based file anchors across Terraform, YAML, and TypeScript while optional gaps surface as non-blocking `warning` findings:
     ```sh
     archsig lock
     archsig verify --snapshot v_dev_defaults --include-optional --locked -H
     ```
  2. **Derive Law-driven QA specs and expose coverage blind spots**: Generate boundary, partition, and guard test specs directly from Laws, then check whether an exposed test surface hides any unseparated violation pair (`fiber_unseparated`):
     ```sh
     archsig plan-obs --test-cases --snapshot v2_hardened -H
     archsig plan-obs --coverage --snapshot v2_hardened --expose HardeningLaw.session_surface -H
     ```
  3. **Compress PR QA test specs to impacted laws at hunk precision**: Anchor the snapshot base origin to a low-churn manifest (such as `config/manifest.yaml`) and pipe `git diff -U0` into `diff --impact --changed-diff -` so edits outside anchored line ranges do not fan out; chaining `plan-obs --test-cases --from-diff` restricts QA specs strictly to the rules impacted by edited files (e.g., session rules only when editing `src/session.ts`):
     ```sh
     git diff -U0 | archsig diff --impact --changed-diff -
     archsig plan-obs --test-cases --from-diff <h_dif> --snapshot v2_hardened -H
     ```
  4. **Protect deterministic facts from cross-origin drift**: Writing a conflicting `llm_candidate` value onto an already-recorded `static_analysis` slot fails closed with exit `65` (`cross_origin_overwrite_blocked`), guiding engineers to `--candidate` + `archsig triage` (or `triage --compare` -> `record --adopt`).
