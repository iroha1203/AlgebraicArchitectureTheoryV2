# Chapter 5: Practical Use Cases

This chapter walks through nine concrete software engineering scenarios, progressing from everyday specification and coding-convention checks to large-scale refactoring, cross-service verification, and TLA+ integration. Each scenario shows the real-world problem, how to prompt your AI agent, how ArchSig computes the answer, and how to turn the result into safe code changes.

## Scenario Index (From Everyday Basics to Advanced Workflows)

| # | Use Case | Concrete Example | Primary Commands & Queries |
| --- | --- | --- | --- |
| 1 | [\[Basic\] Check specs, coding conventions & architecture rules](#use-case-1-basic-check-specs-coding-conventions--architecture-rules) | Auth required on public APIs, layer dependency bans, config bounds | `check`, `evaluate` |
| 2 | [Detect spec-vs-code drift incrementally without reading everything up front](#use-case-2-detect-spec-vs-code-drift-incrementally-without-reading-everything-up-front) | Billing & invoice cancellation invariants with targeted follow-up reads, closed-cover unrepairability proofs & counterexample operation words | `check`, `evaluate`, `needed`, `shigure_partial`, `shigure_safe_scheme`, `shigure_open_repair` |
| 3 | [Verify change feasibility & compute repairs before editing](#use-case-3-verify-change-feasibility--compute-repairs-before-editing) | Ledger balance transfer, guard adjustments & future requirement lift resilience | `prepare`..`apply`, `shigure_preservation`, `shigure_solve`, `shigure_interaction`, `shigure_safe_scheme`, `shigure_multi_lift` |
| 4 | [Check freshness, narrow impact & re-verify after edits](#use-case-4-check-freshness-narrow-impact--re-verify-after-edits) | Ongoing refactoring of shared pricing/auth logic & boundary-pinned internal replacement checks | `evidence --all`, `impact`, `reobserve`, `shigure_open_repair` |
| 5 | [Prioritize conflicts across static analyzers, LLMs & specs](#use-case-5-prioritize-conflicts-across-static-analyzers-llms--specs) | Mismatched retry limits & public API contracts | `static_analysis` + `Snapshot.candidates`, `shigure_multisource`, `reobserve` |
| 6 | [Assemble team work, merge parallel PRs & stage migrations](#use-case-6-assemble-team-work-merge-parallel-prs--stage-migrations) | Order/inventory/billing edits, minimal interface completion, 3+-way parallel merge & protocol v1 -> v2 migration | `assemble`, `assemble_map`, `shigure_diagram`, `shigure_visibility`, `shigure_path`, `shigure_transfer`, `shigure_migration_plan`, `shigure_multi_lift` |
| 7 | [Check cross-language, cross-service rules](#use-case-7-check-cross-language-cross-service-rules) | Go API x TypeScript UI x Rust worker alignment & internal replacement under partitioned observations | Shared Atom definition, `check`, `shigure_occurrence`, `shigure_visibility`, `shigure_migration_plan`, `shigure_open_repair` |
| 8 | [Filter concurrent designs with TLA+ (TLC)](#use-case-8-filter-concurrent-designs-with-tla-tlc) | Multi-worker inventory/slot claim protocols | `tla export`, TLC, `tla ingest`, `run` |
| 9 | [Pinpoint the minimal code to inspect in ambiguous legacy systems](#use-case-9-pinpoint-the-minimal-code-to-inspect-in-ambiguous-legacy-systems) | Cutting investigation cost on undocumented modules, minimal linear realization recovery & bounded isomorphism check, finite prime-power integer repair & zero reflection | `shigure_robustness`, `shigure_observations`, `shigure_hankel_realization`, `shigure_integer_obstruction`, `law-fibers` |

---

## Use Case 1: [Basic] Check Specs, Coding Conventions & Architecture Rules

### The Problem (Example: Auth on Public APIs, Layer Boundaries & Config Limits)
Many everyday team rules are hard to express in syntax-only linters and end up checked manually during code review:
- Every public API handler must pass through an authentication check.
- Domain-layer modules must not import infrastructure-layer modules directly.
- Outbound client timeouts must stay within configured upper bounds.

ArchSig's simplest and most common use case is declaring those specs, coding conventions, or architecture rules directly as Laws and checking all observed modules/endpoints at once.

### Prompting Your AI Agent (Bundled SKILL Path)
```text
Follow <bundle>/skills/archsig-observe/SKILL.md to check whether
src/api/ and src/domain/ follow our team conventions.

1. Current implementation: Public endpoints in src/api/ and modules in src/domain/.
2. Rules (Laws) to preserve:
   - Every public endpoint must perform an authentication check.
   - Domain-layer modules must not directly import infrastructure modules.
3. Allowed changes: None (verification only).
4. Goal: List any violating endpoints or modules along with their exact source locations.
```

### Example Law & CLI Run
The Law stays concise (`when` scopes each rule to the matching items):

```text
law "archsig.law/2" semantics "archsig/0.6.0";

reading ApiConventions {
  use vocabulary ApiModel version "1" digest "sha256:...";

  law required authRequiredOnPublicApi(ep: Endpoint) when ep.isPublic:
    ep.checksAuth;

  law required noInfraDependencyInDomain(m: Module) when m.isDomainLayer:
    not m.importsInfra;
}
```

Running `check` without binding a single subject checks every `Endpoint` and `Module` in the snapshot universally:

```sh
"$cli" run \
  --project "$work/project.json" \
  --ask 'auth=check(ApiConventions.authRequiredOnPublicApi)' \
  --ask 'layer=check(ApiConventions.noInfraDependencyInDomain)' \
  --format human
```

### Reading the Result & Acting on It
- **All checks pass (`established`, exit `0`)**: Every observed endpoint and module satisfies the conventions. (On an unbound universal `check`, the top-level `applicability` is `"applicable"` and vacuously passes as `established` even when zero subjects match `when`; inspect per-row `applicability` in `instances[]`—`"not_applicable"` for unmatched rows—and checked counts, or bind an individual subject with `bind.ep=...`, to verify that targets actually fell inside the guard.)
- **Violation found (`refuted`, exit `1`)**: ArchSig pinpoints the exact offending subject (such as `ep = @v1/export_csv`) with its source file and UTF-8 byte span so you can fix the missing auth guard or forbidden import and re-verify.
- Starting with straightforward `check` (and `evaluate`) queries like this is the easiest way to adopt ArchSig on any repository.

---

## Use Case 2: Detect Spec-vs-Code Drift Incrementally Without Reading Everything Up Front

### The Problem (Example: Billing & Invoice Cancellation)
In a payment service's billing module, you want to verify two invariants: "cancelled invoices never reach a balance-update statement" and "net totals after discounts stay non-negative." Documentation is outdated, and unit tests do not cover every branch combination. Reading the entire module up front is expensive, while asking an LLM to eyeball everything risks blind spots or guesswork.

### Prompting Your AI Agent (Bundled SKILL Path)
```text
Follow <bundle>/skills/archsig-observe/SKILL.md to verify our billing logic.
1. Current implementation: Invoice finalization, cancellation, and refund flows under services/billing/.
2. Rules (Laws) to preserve:
   - Cancelled invoices must never reach any state update (required).
   - Discounted total amounts must never be negative (required).
   - Check whether rejected branches return normally rather than throwing (optional hypothesis).
3. Allowed changes: Verification only (no code edits).
4. Goal: Report concrete counterexamples with source spans for any violation, and identify the exact missing fields to read next if anything is undetermined.
```

### How ArchSig Computes It
The agent encodes mandatory requirements as `law required`, unconfirmed hypotheses as `law optional`, and records only the currently read fields in the ArchMap before running:

```sh
"$cli" run \
  --project "$work/project.json" \
  --ask 'val=evaluate(Billing.netAmount,bind.s=@v1/inv_cancel)' \
  --ask 'ok_guard=check(Billing.noUpdateAfterCancel,bind.s=@v1/inv_cancel)' \
  --ask 'ok_nonneg=check(Billing.nonNegativeTotal,bind.s=@v1/inv_cancel)' \
  --ask 'need=needed($ok_nonneg)' \
  --format human
```

### Reading the Result & Acting on It
- **When `undetermined` (exit `2`) appears**: `needed($ok_nonneg)` returns the exact missing `(snapshot, subject, field)` tuple (for example, `discountCap` on `inv_cancel`). The agent reads only that piece of code and re-runs instead of scanning unrelated files.
- **When `refuted` (exit `1`) appears**: ArchSig outputs the counterexample branch/values together with file SHA-256 digests and UTF-8 byte spans—pointing directly to bugs such as an exception-handler path falling through into a state update.
- **Evaluating under partial data**: Even while some fields remain unobserved, `shigure_partial` evaluates everything decidable via strong Kleene three-valued logic and extracts Minimal Unsatisfiable Subsets (MUS) if recorded facts already contradict each other.
- **Isolating initial states that violate invariants after arbitrary sequences of unguarded global polynomial operations**: When state transitions can be expressed without branch guards as global polynomial updates, `shigure_safe_scheme` computes the maximal safe state subset preserved across arbitrary operation words and its stabilizing word length ($m_0$), returning the shortest counterexample operation sequence for any unsafe initial state.
- **Proving unrepairability from a closed partial observation without reading external modules**: Given already-observed closed-cover cells, pinned faces, and external permission constraints, `shigure_open_repair` constructs a dual-functional certificate proving that no ambient extension can repair the defect—stopping wasted investigation before scanning unread external code.

---

## Use Case 3: Verify Change Feasibility & Compute Repairs Before Editing

### The Problem (Example: Ledger Balance Transfers & Fee Adjustments)
You need to add a new adjustment operation to an accounting ledger while preserving conservation invariants such as `balance + reserve = 0`. Before writing code, you want to know whether a valid solution exists within allowed parameter tweaks—and if not, which constraints collide.

### Prompting Your AI Agent (Bundled SKILL Path)
```text
Follow <bundle>/skills/archsig-observe/SKILL.md to check change feasibility.
1. Current implementation: balance and reserve update operations under services/ledger/.
2. Rules (Laws) to preserve: balance + reserve = 0 before and after every operation.
3. Allowed changes: Only the delta parameter d applied to balance and reserve may vary (keep conservation laws fixed).
4. Goal: Find the minimal change scope and concrete parameter values that satisfy all rules, or pinpoint conflicting constraints if no solution exists.
```

### Pattern A: Stepwise Repair Loop (Minimal Scope & Candidate Selection)
Chain problem setup, minimal scope enumeration, full solving, candidate extraction, application, and re-checking in one `run`:

```sh
"$cli" run \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation.json" \
  --ask 'p=prepare(Rule.Target,using=Rule.Adjust,on=@v1/root)' \
  --ask 'r=scopes($p.problem)' \
  --ask 's=solve($p.problem,within=$r.ranges[0],mode=solutions)' \
  --ask 'c=candidate($s.solutions,index=0)' \
  --ask 'a=apply($c.assignment,in=$s.solutions)' \
  --ask 'recheck=check(Rule.Target,on=$a.object)' \
  --out "$work/repair-loop"
```

- Insert `observe(..., output=decision)` (feasibility only) or `observe(..., output=assignment)` (concrete value selection) beforehand to minimize additional code reading.
- Try the bundled finite and integer loop examples via `sh "$skill/scripts/run-common-loop.sh" "$cli" "$work/finite" finite missing`.

### Pattern B: Direct Parametric Solving with SHIGURE
For polynomial and affine preservation rules, run `shigure_preservation`, `shigure_solve`, and `shigure_interaction` directly on standard `reading` blocks (via automatic conversion):

```sh
"$cli" run \
  --project "$skill/assets/cli-workflow/project.json" \
  --ask 'pres=shigure_preservation(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --ask 'sol=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --format human \
  --out "$work/shigure-solve"
```

### Reading the Result & Human Decisions
- **Solution found (`established`)**: Review restored parameters and `reevaluation.scope: "mathematical_model_reevaluation"`. When multiple valid solutions or scopes exist, a human selects the preferred option based on maintainability and cost (Decision Point 4).
- **No solution (`refuted`)**: Inspect `empty_witness` (machine-checked unsatisfiability certificate) or `shigure_interaction` to see which constraint subset collides, then ask a human which requirement or allowed-change boundary to revise (Decision Point 3).
- **Watch for non-unique `repair`**: If `repair` returns `refuted` with `existence == established`, multiple valid solutions exist rather than none—switch to Pattern A (`prepare` -> `solve` -> `candidate` -> `apply`).
  - To balance allowed repair scopes (freezing changes on selected edges) against extra observation cost, run `shigure_repair_obs` to jointly compute the three-term conservation law, integer residue/free obstruction separation, and the Pareto front (including non-convex fronts) of overwrite scopes vs. observation costs.
  - When you need to verify that edited operations preserve invariants across **arbitrary-length sequences** rather than finite step bounds, declare `shigure safe_scheme` and run `shigure_safe_scheme`. It derives `stabilizing_word_length` ($m_0$) from ideal stabilization, verifies full-word closure identities, preserves non-reduced structure, and checks both standard and dual-number perturbation (`R[eps]/(eps^2)`) probes.
  - To check whether a proposed edit candidate can still absorb **future requirement extensions** via internal adjustments alone—and whether extra rules lose any tangent directions—declare `shigure multi_lift` (`future_req`) and run `shigure_multi_lift`. It checks first-order requirement lifts, smooth local charts via Fitting minors, and tangent/obstruction equivalence across representation changes.
- **Back to real code**: After applying the chosen change to source code, run your build/tests and re-verify on the new revision (Use Case 4).

---

## Use Case 4: Check Freshness, Narrow Impact & Re-Verify After Edits

### The Problem (Example: Ongoing Refactoring of Shared Pricing or Auth Logic)
A pull request modifies a shared module in an actively developed repository. Re-verifying every rule from scratch is wasteful, yet trusting outdated verification results is dangerous. You want to know which recorded facts went stale and re-check only the affected rules.

### Workflow
```sh
# 1. Verify file SHA-256 digests and UTF-8 byte spans across the repository
"$cli" evidence \
  --archmap "$work/observation-v1.json" \
  --root "/path/to/target-repo" \
  --all \
  --jobs 4 \
  --format human

# 2. Compute the impact scope (invalidation_cone) from stale observations
"$cli" impact \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation-v1.json" \
  --root "/path/to/target-repo" \
  --ask-file "$work/queries.asks" \
  --format human

# 3. Re-observe affected code into a new snapshot (observation-v2.json) and compare
"$cli" reobserve \
  --before-archmap "$work/observation-v1.json" \
  --before-ask-file "$work/queries.asks" \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation-v2.json" \
  --ask-file "$work/queries.asks" \
  --format human \
  --out "$work/reobserve-1"
```

### Practical Payoff
- **Mechanical staleness detection (`evidence --all`)**: Even a 1-byte change flags affected records under `stale_atoms` (exit `1`), preventing stale conclusions from slipping through.
- **Semantic impact propagation (`impact`)**: Even if an edited field `x` does not appear directly in a rule, constraints like `x = y` propagate impact to rules using `y`. Unrelated rules in `unaffected` do not need re-reading.
- **Clear before/after diff (`reobserve`)**: Keeping old and new revisions as separate snapshots lets you verify via `shigure.transitions` and `shigure.delta_slots` whether prior refutations turned `established` and whether any other rule regressed.
- **Checking that internal replacement keeps boundaries pinned**: During ongoing refactoring where external callers must remain unaffected, `shigure_open_repair` verifies shared-relation preservation (`before` vs. `after`), checks boundary-pinning counterexamples (even across multiple boundary variables or finite-field configurations), and tests invariance under subdivision and strict isomorphism.

---

## Use Case 5: Prioritize Conflicts Across Static Analyzers, LLMs & Specs

### The Problem (Example: Mismatched Retry Limits & Timeouts)
Suppose three sources disagree about a service's retry configuration:
- **Static analyzer / compiler** reads a constant from code: `configured_retries = 3`
- **Specification document** requires: `spec_retries = 5`
- **LLM code reading** infers an effective limit from a wrapper: `effective_limit = 5` (unverified hypothesis)

In ad-hoc AI reviews, the model often silently picks one value and hides the contradiction. ArchSig preserves all competing sources and computes exact conflicts and review priority.

### Recording Rules by Source

| Source | `Origin.mode` | `Origin.kind` | Placement in ArchMap |
| --- | --- | --- | --- |
| Static analyzer (`cargo clippy`, `go vet`, `tsc`, `ruff`, etc.) | `observed` | `static_analysis` | Confirmed `atoms[]` (or also in `candidates[]` when contested) |
| LLM code reading (intent, wrapper-context hypotheses) | `proposed` | `llm_candidate` | Unverified `Snapshot.candidates[]` (never promoted without confirmation) |
| Specification / design / coding convention | `specification` | `human_adopted` | Rule basis, or comparison snapshot / `candidates[]` |
| Human-verified code fact | `observed` | `human_adopted` | Confirmed `atoms[]` in a new snapshot |

> **Never inject tool warnings as verdicts**: Do not store `has_warning = true` or `rule_violated = true` as Atom values. Record raw values (constants, visibility flags, caller counts) and let ArchSig compute compliance via the Law.

### Runnable Example (Bundled `skills/archsig-observe/assets/static-analysis-intake/`)
```sh
intake="$skill/assets/static-analysis-intake"

# 1. Prioritize conflicting candidates with 1-based source line numbers via --root
"$cli" run \
  --atom-definition "$intake/intake.atoms.json" \
  --law "$intake/intake.law" \
  --archmap "$intake/intake.archmap.json" \
  --root "$intake" \
  --ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v1_static,bind.RetryPolicy=@v1_static/policy1)' \
  --format human

# 2. After checking real code and recording the confirmed snapshot, verify resolution
"$cli" reobserve \
  --before-archmap "$intake/intake.archmap.json" \
  --before-ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v1_static,bind.RetryPolicy=@v1_static/policy1)' \
  --atom-definition "$intake/intake.atoms.json" \
  --law "$intake/intake.law" \
  --archmap "$intake/intake-resolved.archmap.json" \
  --ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v2_resolved,bind.RetryPolicy=@v2_resolved/policy1)' \
  --format human
```

### Reading the Result & Acting on It
- **Catches higher-order conflicts**: Even when every pair of sources agrees, three or more together can contradict the Law. `shigure_multisource` enumerates all `minimal_conflict_sets`, `minimal_supports`, and `min_cost_supports`.
- **Direct review order**: Passing `--root` populates `multisource.triage_items[]` ordered by priority (`high_llm_candidate` -> `medium_conflict` -> `low_unverified`) with 1-based `line_start` / `line_end` spans. Engineers inspect the top-ranked lines first, discard wrong hypotheses, and record confirmed facts in a new snapshot (Decision Point 2).

---

## Use Case 6: Assemble Team Work, Merge Parallel PRs & Stage Migrations

### The Problem (Example: Order / Inventory / Billing Edits & Protocol v1 -> v2 Migration)
Large changes frequently fail at integration boundaries even when every local module passes its own checks:
- **Subsystem drift**: Separate engineers (or AI agents) update orders, inventory, and billing; each module satisfies local rules, but shared transaction IDs or state mappings disagree globally.
- **Parallel PR collisions**: PR-A (billing logic) and PR-B (discount logic) branch from the same base; you want to know whether both can merge together while preserving all Laws.
- **Staged API migration**: Moving clients from v1 to v2 requires an intermediate v1.5 step, and legacy client operations must remain valid throughout the transition.

### Choosing the Right Queries

| Goal | Queries / Command | How It Helps |
| --- | --- | --- |
| **Assemble subsystem models** | `assemble`, `assemble_map`, `reobserve --alignment` | Build a global `object` from participant models and shared interfaces, then **check the original Law on the assembled whole**. Across revisions, `reobserve --alignment` tracks whether prior candidates remain valid (`retained` vs. `excluded`). |
| **Reconcile parallel PRs** | `shigure_diagram` | Compute integration parameters and commutativity residuals across branching change diagrams (PR-A / PR-B), restoring and verifying all vertices and edges. |
| **Find staged migration paths** | `shigure_path` | Search for valid intermediate step sequences between fixed or enlarged protocols and pinpoint rejected steps. |
| **Verify state & operation transfer** | `shigure_transfer` | Verify valid-state transfer lifts, preservation of shared operation words, lifting of legacy operations, and multi-step composition domains. |
| **Minimal public interface completion** | `shigure_visibility` | Check local visibility across allowed changes and detect false matches in public-only checks (e.g., agreeing on `x + y` while choosing incompatible internal pairs `(0, 0)` vs `(1, -1)`), then enumerate inclusion-minimal and min-cost additional public readouts. |
| **Plan simultaneous width, bridges & cost** | `shigure_migration_plan` | Optimize vertex stage placement and minimal temporary bridge sets (`named_bridges`), compute optimal transition subgraphs with zero-cost cycles (`state_graph`), and recover comparison groupoids via tree-decomposition min-plus DP (`tree_groupoid`). |
| **3+-way change mixing, non-abelian overlap & future requirements** | `shigure_multi_lift` | Verify pairwise mixed and triple lift obstructions (including characteristic 2 and 3 without dividing by 2 or 6, plus pair-indeterminacy shifts), finite automorphism overlap gluing corrections, and future requirement lifts / smooth local charts. |

- Try the bundled assembly demo with `sh "$skill/scripts/run-common-loop.sh" "$cli" "$work/assembled" assembly observed`.

---

## Use Case 7: Check Cross-Language, Cross-Service Rules

### The Problem (Example: Go API Gateway x TypeScript Frontend x Rust Billing Worker)
In polyglot systems, Go's compiler, TypeScript's `tsc`, and Rust's `cargo check` stop at each service boundary. Cross-service mismatches—such as enum codes returned by the API, currency units sent by the UI (dollars vs. cents), or retry budgets assumed by a background worker—often surface only in production.

### How to Apply ArchSig
Because ArchSig's computation core is language-agnostic, you define one shared **Atom definition** for cross-service concepts and feed observations from every service into a unified **ArchMap** and **Law**:

1. **Define a shared vocabulary (Atom definition)**: Model domain concepts like `OrderStatus`, `MoneyUnit`, and `RetryBudget` independently of any programming language.
2. **Collect raw facts per service**: Use each ecosystem's native static analyzer (`go vet`, `tsc`, `cargo clippy`) with `Origin.kind = "static_analysis"` alongside LLM context reading (`llm_candidate`), pinning each fact with its file SHA-256 and UTF-8 byte span.
3. **Check cross-service Laws**: Verify constraints such as "gateway retry cap <= worker retry budget" or "UI and API status/currency mappings preserve a `correspondence`" using `check` and `map`.
4. **Distinguish aliases, conversions, missing interface fields & internal replacement safety**: Where services rename fields vs. apply unit or encoding transformations, run `shigure_occurrence` to check usage-context equivalence and required separating attributes; where partial public summaries hide cross-service mismatches, run `shigure_visibility` for inclusion-minimal and min-cost public interface completions; use `shigure_migration_plan` when cutting over service boundaries step by step within simultaneous change-width and temporary-bridge budgets; and use `shigure_open_repair` to verify boundary-pinned internal replacements and environment-independent impossibility certificates under partitioned cross-service observations.

```text
Go API (go vet + LLM)      ──┐
TS Frontend (tsc + LLM)    ──┼──> Shared Atom definition + Cross-service ArchMap + Law
Rust Worker (clippy + LLM) ──┘           │
                                         ▼
                           archsig check / run (language-agnostic verification)
```

---

## Use Case 8: Filter Concurrent Designs with TLA+ (TLC)

### The Problem (Example: Multi-Worker Inventory / Slot Claim Protocol)
Two workers concurrently claim a single-capacity slot. You want to compare Candidate A (non-atomic check-then-update) against Candidate B (atomic update). Static structure alone cannot catch multi-worker interleavings that double-claim (`claimed > capacity`) or deadlock.

> TLA+ / Java / TLC is optional. ArchSig's core commands and `tla export` / `tla ingest` themselves run without Java.

### Workflow (Bundled `skills/archsig-observe/assets/tla-bridge/`)
```sh
tla_sample="$skill/assets/tla-bridge"

# 1. Export ArchSig state, changes, and required laws to .tla, .cfg, and tla-mapping.json
#    Always supply explicit finite bounds (--bound / --param) for integer (Z) fields/parameters
"$cli" tla export \
  --atom-definition "$tla_sample/claim.atoms.json" \
  --law "$tla_sample/claim.law" \
  --archmap "$tla_sample/claim.archmap.json" \
  --reading ClaimNonAtomic \
  --snapshot cand_a \
  --subject state_a \
  --module ClaimNonAtomic \
  --bound w1_phase=0..2 \
  --bound w2_phase=0..2 \
  --bound claimed=0..2 \
  --bound capacity=1..1 \
  --check-deadlock true \
  --out "$work/tla-cand-a" \
  --create-parents --overwrite

# 2. Run TLC in environments with Java + tla2tools.jar and save stdout/stderr to tlc.log
# java -XX:+UseParallelGC -cp /path/to/tla2tools.jar tlc2.TLC \
#   -workers 1 -config "$work/tla-cand-a/ClaimNonAtomic.cfg" \
#   "$work/tla-cand-a/ClaimNonAtomic.tla" > "$work/tla-cand-a/tlc.log" 2>&1 || true

# 3. Stage the TLC log under --root and ingest it back into ArchMap with SHA-256 and byte-span provenance
#    (The bundled asset includes tlc-cand-a.log so you can test ingest immediately)
cp "$tla_sample/tlc-cand-a.log" "$work/tla-cand-a/tlc.log"
"$cli" tla ingest \
  --mapping "$work/tla-cand-a/tla-mapping.json" \
  --tlc-log "$work/tla-cand-a/tlc.log" \
  --archmap "$tla_sample/claim.archmap.json" \
  --root "$work" \
  --snapshot-id tla_cand_a \
  --record-entity ClaimModel.TlaCheckRecord \
  --record-subject rec_cand_a \
  --out "$work/claim-after-tla.archmap.json" \
  --create-parents --overwrite

# 4. Re-evaluate the ingested counterexample state and selection rules inside ArchSig
"$cli" run \
  --atom-definition "$tla_sample/claim.atoms.json" \
  --law "$tla_sample/claim.law" \
  --archmap "$work/claim-after-tla.archmap.json" \
  --ask 'ce=check(ClaimNonAtomic.withinCapacity,bind.s=@tla_cand_a/state_a_ce)' \
  --ask 'sel=check(ClaimSelection.candidateSurvivesBoundedCheck,bind.r=@tla_cand_a/rec_cand_a)' \
  --ask 'unbounded=check(ClaimSelection.unboundedDomainExhausted,bind.r=@tla_cand_a/rec_cand_a)' \
  --format human
```

### Reading the Result & Selecting a Design
- **Candidate A (`verdict: "counterexample_found"`)**: TLC's final counterexample state is written back as raw values on `<subject>_ce`, so ArchSig itself computes `refuted` on `withinCapacity`, ruling out Candidate A with traceable evidence.
- **Bounds (`bound_exceeded`) vs. deadlocks (`deadlock_found`)**: Recorded separately (`type_ok_violated` vs. `deadlock_found`) from invariant violations, clearly showing whether to widen `--bound` or fix transition logic.
- **No over-generalization on Candidate B**: Even when bounded checking passes (`bounded_variable_count > 0`), `unboundedDomainExhausted` evaluates to `refuted`, keeping finite-bound passes strictly distinct from unbounded proofs.
- **Choosing between TLA+ (TLC) and `shigure_safe_scheme`**:
  - Use **TLA+ (`tla export` / TLC / `tla ingest`)** for concurrency, interleavings, deadlocks, and guarded or non-polynomial transitions under finite state bounds.
  - Use **`shigure_safe_scheme`** when transitions are **unguarded global polynomial operations** and you want an algebraic proof over **unbounded operation-word lengths** (`stabilizing_word_length` $m_0$, closure identities, and maximal safe state schemes; guarded operations automatically report `applicability_condition_not_met` so branch-heavy protocols stay routed to TLA+ or bounded tools).

---

## Use Case 9: Pinpoint the Minimal Code to Inspect in Ambiguous Legacy Systems

### The Problem (Example: Modifying an Undocumented Legacy Module)
When modifying a long-lived legacy module, the code often admits multiple plausible interpretations (for instance, whether a flag triggers tax exemption depends on external caller configuration). Guessing one interpretation risks production bugs, yet auditing 50 surrounding files is impractical.

### How to Apply ArchSig
1. **Keep all consistent interpretations**: Rather than forcing a single guess, model the competing interpretations as a `shigure family`.
2. **Check whether a robust solution exists (`shigure_robustness`)**: If a candidate change preserves the Laws under *every* consistent interpretation, you can proceed safely without further archaeology.
3. **Compute the minimal extra checks (`shigure_observations` / `shigure_repair_obs`)**: When interpretations disagree on the verdict, ArchSig calculates the **inclusion-minimal, minimum-cost set of code observations** needed to decide the outcome—letting engineers inspect just a handful of lines to settle the ambiguity (Decision Point 2). When branching follow-up checks based on prior answers reduces worst-case cost compared to static monitoring sets, `shigure_repair_obs` (`adaptive` / `from_observations`) builds an optimal adaptive decision tree.
4. **Sanity-check observation granularity (`law-fibers`)**: For a finite enumerated table of cases, run `archsig law-fibers --table table.json` to verify whether your chosen observation attributes cleanly separate passing vs. failing cases (no two cases with identical observations and opposite rule verdicts).
5. **Recover and compare minimal linear state realizations from bounded input/output tables (`shigure_hankel_realization`)**: When analyzing near-black-box legacy transition modules, use `shigure_hankel_realization` to reconstruct minimal input, output, and operation matrices from finite input/output tables up to word length $2N-1$, verify integer-domain reachability/observability (separating dual surjectivity and cokernel torsion), and check whether two minimal realizations are isomorphic or separated by an explicit `shortest_separating_word`.
6. **Check integer repairability over finite prime powers, zero reflection, and discrete harmonic period bounds (`shigure_integer_obstruction`)**: When rational solutions fail to yield integer repairs, isolate the finitely many prime-power congruences ($\mathbb{Z}/p^\alpha\mathbb{Z}$) with CRT lifting cross-checked against SNF, test whether comparison maps reflect zero cohomology via mapping cone kernels, and verify discrete Hodge–Laplacian spectral products and dual-cycle period lower bounds.

---

Previous: [Chapter 4: Inputs, Outputs & How to Read Results](04-inputs-and-outputs.md) | [Index](README.md) | Next: [Chapter 6: CLI & Query Reference](06-cli-and-queries.md)
