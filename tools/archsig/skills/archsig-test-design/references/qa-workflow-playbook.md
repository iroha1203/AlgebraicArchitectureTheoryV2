# Law-Driven QA Workflow Playbook

This reference provides concrete command chains for `$archsig-test-design`. All commands use existing ArchSig top-level subcommands (`plan-obs`, `diff`, `verify`, `record`, `lock`, `tla`).

## 1. Full Law Test Design (Boundary, Partition, Negative, Guard, Sequence)

```sh
# 1. Confirm model syntax and anchor freshness
archsig fmt --check
archsig lock --check

# 2. Derive JSON evidence (for programmatic test translation) and Markdown table (for QA review)
archsig plan-obs --test-cases --snapshot v1
archsig plan-obs --test-cases --snapshot v1 -H
```

Check `certificates.test_cases` in the saved evidence document:
- `cases[]`: Every entry has `id`, `category`, `law_decl`, `given`, `when`, `then` (`expected_verdict`, `detail`, `violated_invariants`), `observed_slots`, `source_anchors`, and `evaluator_verified: true`. Currently covers single-entity-parameter `invariant` / `operation` declarations.
- `omitted_cases[]`: Unbounded, nonlinear, multi-entity-parameter (e.g., `(s: System, m: Owned<Module, s>)`), or unobserved declarations that were intentionally **not** fabricated. Address missing observations via `record`, model standalone QA rules with a single entity parameter (`Ref<Owner>` / flat fields), or document manual QA checks.

## 2. Specification Coverage Diagnosis (Detecting Test Blind Spots)

```sh
# Check whether declared views/exposes can distinguish passing vs violating states
archsig plan-obs --coverage --snapshot v1 --expose <obs1> --expose <obs2>

# Include fault hypotheses in an interpretation with a repair goal
archsig plan-obs --coverage --interpretation faults --change Law.fix --goal repair --expose <obs1>
```

Reading the result (`certificates.coverage_diagnosis` is populated on `established`, `refuted`, and `undetermined`; targets single-entity-parameter `invariant` / `operation` / `expose` declarations):
- `status: "covered"` -> Current observations separate passing/failing or guard-pass/reject fibers.
- `status: "fiber_unseparated"` -> A violation or fault produces the exact same observation as a normal state (blind spot). Add the minimum-cost `recommended_addition` listed in `candidates[]` (`coverage_recommendation`) to your test assertions or probes.
- `status: "unobserved"` -> Missing slots block evaluation; observe and `record` them first.

## 3. PR Diff Minimal QA Regression Plan (`--from-diff`)

```sh
# 1. Compute exact impact scope from unified diff hunks (or changed file paths via --changed)
git diff -U0 | archsig diff --impact --changed-diff -
# Or file-level: archsig diff --impact --changed src/billing.rs --changed src/helper_unmodeled.rs

# 2. Derive test cases scoped strictly to impacted Law declarations
archsig plan-obs --test-cases --from-diff <diff_handle> --snapshot v1 -H
```

- Stale `<diff_handle>` (if files/Laws changed after `diff`) fails closed with `stale_handle` (exit `65`).
- Any changed file absent from `.archmap` anchors is carried forward as an `unmodeled_changed_path` warning so unmodeled code is never silently treated as verified.

## 4. TLC Counterexample Regression (`--from-tla`)

```sh
# After running TLC externally and ingesting its log:
archsig tla ingest --mapping .archsig/tla/run1/tla-mapping.json --tlc-log .archsig/tla/run1/tlc.log --map maps/main.archmap --snapshot ce_run1
archsig plan-obs --test-cases --from-tla <tla_ingest_handle> -H
```

Converts the full multi-step `trace_steps[]` into a `tla_counterexample_regression` Given/When/Then scenario, re-verified by the normal Evaluator on the ingested counterexample snapshot.

## 5. Failure Debugging Loop (`--observe` -> 2nd Move -> Common Minimal Repair)

```sh
# 1. Plan adaptive observations for repair decision
archsig plan-obs --interpretation faults --change Law.fix --goal repair --adaptive

# 2. Narrow fiber with actual measurement (round 1 -> selects minimum-cost 2nd probe)
archsig plan-obs --from <h1_handle> --observe probe_1=1

# 3. Narrow again until goal_decided == true -> decodes common_minimal_repair
archsig plan-obs --from <h2_handle> --observe probe_2=0

# 4. Independently verify the decoded repair overlay on the observed snapshot
archsig verify --snapshot s_observed --on <h3_handle>#0
```
