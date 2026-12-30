# TLA+ (TLC) Round-Trip Bridge

For `when`-guarded state transitions (`operation`), concurrent multi-entity / multi-subject interleaving, and temporal reachability (`--eventually`), export a TLA+ specification from the Unified IR with `archsig tla export`, run TLC externally, and ingest TLC results back into `.archmap` with `archsig tla ingest`. The `archsig` binary itself requires no Java or TLC runtime, and the Unified DSL stays free of TLA+-specific syntax.

## 1. Detecting Guarded Transitions and Exportable Subset

Running `verify --all-words` on an `operation` whose `when` guard or control branch depends on numeric or unbounded values (e.g., `x > 0`, `d >= 1`) fails closed with `undetermined` (exit `2`, code `guarded_operation_requires_model_check`) and suggests `run_tla` (`tla export`), whereas purely finite-control guards (`Bool`/finite `data` enums with polynomial numeric updates) are decided directly by `verify --all-words`. Before exporting to TLA+, confirm your target module satisfies the exportable subset (violations stop cleanly with exit `64`, `65`, or `69`):

| Item | Exportable Requirement | Failure Code / Exit |
| --- | --- | --- |
| Operations & target entities | `--law-module` must define `>= 1` `operation` (optionally filtered via `--op <OP>...`). Supports **single or multiple entities** (e.g., `Order` x `Inventory`) and **multiple subjects of the same entity** (`--subject w1 --subject w2`) with interleaving action families. `invariant required` may take 1+ entity args (`invariant optional` is logged in `excluded_optional_invariants`). | `missing_operations` (`65`), `unknown_op` (`64`), `unsupported_operation` / `unsupported_invariant` (`69`) |
| Field & op parameter types | `Z`, `Bool`, nullary finite `data` enums, and 1-level `Option<T>` over those types (`Option<Z>`, `Option<Bool>`, `Option<DataEnum>`). Disallowed: `Q`, `Fp`, `Text`, `Option<Q>`, nested `Option<Option<T>>`, `List`, `Set`, `Map`, `Ref`, `Owned`, `Tuple`, `Fn`, parameterized `data`. | `unsupported_field_type` / `unsupported_param_type` (`69`) |
| Initial snapshot state | Every field of every selected subject (or `--on HANDLE#IDX`) must be `Known` (`missing` is never defaulted). | `unobserved_field` (`65`) |
| Finite bounds (batch reported) | Every `Z` / `Option<Z>` field requires `--bound KEY=MIN..MAX` (`KEY` may be `subject.field`, `Schema.Entity.field`, `Entity.field`, or `field`; init must lie inside `[MIN, MAX]`). Every `Z` / `Option<Z>` op param requires `--param op.arg=MIN..MAX`. All missing `--bound`/`--param` keys are reported together in one error with copy-pasteable suggested flags. | `missing_bound` / `init_out_of_bound` / `missing_param_bound` / `conflicting_bound` (`65`) |
| Expressions | `Bool`/`Z`/nullary enum/`none`/`some(...)` literals, `(expr : Type)`, `x.field`, op params, non-recursive `view`, unary `not`/`-`, binary `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`, `rem(e, m)` (`%`), `let x = e in b` (`LET ... IN`), `if ... then ... else ...`, and ordered `match` (`CASE`). | Rejected (`69`): `forall`/`exists`/`in`/`owned`/comprehensions/nested field access/tuple calls |
| Projection flags (DSL-unpolluted) | `--op <OP>...` filters exported operations; `--state-constraint <VIEW>...` projects existing `Bool` `view`s to `CONSTRAINT`; `--eventually <VIEW>...` + `--fairness weak\|strong\|none` (default `weak`) projects existing `Bool` `view`s to `PROPERTY Prop_<view> == <>(...)` with `SPECIFICATION Spec`. | `unknown_view` (`65`), `invalid_projection_view` (`69`), `conflicting_flags` / `invalid_fairness` (`64`) |

## 2. Exporting (`archsig tla export`)

```sh
archsig tla export \
  --workspace "$work/ws/archsig.workspace" \
  --law-module SafeRules \
  --snapshot v0 \
  --subject w1 --subject w2 \
  --bound w1.bal=0..12 --bound w2.bal=0..12 \
  --param transfer.d=1..4 \
  --op transfer \
  --state-constraint total_bounded \
  --eventually settled --fairness weak \
  --out "$work/ws/.archsig/tla/run1" \
  --create-parents --overwrite
```

- Pass `--law-module MOD` (not the global `--law PATH` file flag). Use repeatable `--subject ID` for multi-subject interleaving, or `--on <solve_handle>#0` / `--on <minimal_realization_handle>` instead of `--snapshot`.
- **Incremental re-export (`--from-mapping`)**: Pass `--from-mapping "$tlc_dir/tla-mapping.json"` to inherit `--law-module`, `--snapshot` (or `--on <handle>` when `source_handle` is recorded), `--subject`, `--bound`, `--param`, `--op`, `--state-constraint`, `--eventually`, `--fairness`, and `--check-deadlock` from a prior export, overriding only the flags you supply on the command line (e.g., widening one `--bound`, or overriding `--law-module`, which re-scopes inherited `--state-constraint`/`--eventually` views to the new module and fails closed with exit `65` if missing). Note that `--fairness weak|strong` applies at the `Next`-action level (`WF_vars(Next)` / `SF_vars(Next)`), not per-action.
- Deadlock checking (`CHECK_DEADLOCK TRUE`) defaults to `true`; disable with `--no-check-deadlock` or `--check-deadlock false` (combining both returns exit `64`).
- Writes `<Module>.tla`, `<Module>.cfg`, and `tla-mapping.json` (`format: "archsig.tla-mapping/1"`) atomically into `--out`. Missing parent dirs fail (`64`) unless `--create-parents` is given; existing `--out` fails (`64`) unless `--overwrite` is set; symlinks are always rejected.

## 3. Running TLC Correctly

Run standalone TLC without `-tool`, without `-continue`, and **never** append with `>>` (concatenated logs are rejected as `invalid_tlc_log`, exit `65`):

```sh
tlc_dir="$work/ws/.archsig/tla/run1"
# Standard Java JAR invocation (or `tlc` wrapper on PATH)
set +e
java -cp /path/to/tla2tools.jar tlc2.TLC \
  -config "$tlc_dir/SafeRules_v0.cfg" \
  "$tlc_dir/SafeRules_v0.tla" > "$tlc_dir/tlc.log"
tlc_rc=$?
set -e
```

- TLC exits non-zero when it discovers an invariant counterexample, deadlock, temporal/liveness violation, or `TypeOK` bound violation. Always proceed to `archsig tla ingest` afterward so ArchSig parses and classifies the log formally.

## 4. `TlcCheckRecord` Schema & Ingest Provenance

To record structured TLC metrics alongside traces, declare the 7 exact raw fields below (no conclusion injection allowed) and Law predicates separating bounded checks from unbounded exhaustion:

```archsig
schema ClaimSchema version 1 {
  entity Acct "bounded account" {
    bal: Z "current balance";
  }
  entity TlcCheckRecord "raw TLC search metrics" {
    states_generated: Z "total generated states";
    distinct_states: Z "distinct reachable states";
    depth: Z "explored diameter depth";
    counterexample_length: Z "counterexample length (0 if none)";
    deadlock_found: Bool "whether TLC reached deadlock";
    type_ok_violated: Bool "whether TypeOK bound was exceeded";
    bounded_variable_count: Z "number of bounded Z variables";
  }
}
```

In your `.law` file, evaluate:
`view candidate_survives_bounded_check(r: TlcCheckRecord): Bool = r.distinct_states > 0 and r.counterexample_length == 0 and not r.deadlock_found and not r.type_ok_violated;`
and `view unbounded_domain_exhausted(r: TlcCheckRecord): Bool = candidate_survives_bounded_check(r) and r.bounded_variable_count == 0;`.

- **Separated `--root` and `--dir` paths**: `tla ingest` accepts `--mapping` and `--tlc-log` inside either `workspace.root` or the separated workspace directory (paths outside both or symlinks fail with exit `65`). Files under `workspace.root` receive `@ "rel/path:L1-L2"` anchors tracked by `archsig.lock`; files under the separated workspace dir (e.g., `$work/ws/.archsig/tla/run1/`) omit `@` and record metadata in the `origin` `note` field (`tlc_log=...`).
- **Origin provenance**: If the exported source snapshot was `specification`, ingested facts get `Origin.mode = specification`; otherwise (`observed` / `proposed`) they get `Origin.mode = proposed` (`via runtime_observation`). `observed` snapshots are never polluted.

## 5. Ingesting Results and Handling All 6 Outcomes (`archsig tla ingest`)

```sh
archsig tla ingest \
  --workspace "$work/ws/archsig.workspace" \
  --mapping "$tlc_dir/tla-mapping.json" \
  --tlc-log "$tlc_dir/tlc.log" \
  --map maps/claim.archmap \
  --snapshot tla_run1 \
  --record-entity ClaimSchema.TlcCheckRecord \
  [--record-subject rec_run1] \
  -H
```

(`tla ingest` is disallowed under `--locked`.) Full counterexample traces (`trace_steps[]` with per-step action, `archsig_operation`, state values, `diff` from previous state, and `lasso_loop_start`) are persisted in `evidence` and rendered as a human-readable `Timeline` under `-H`. Handle all 6 ingestion outcomes (grouped into 5 rows below) deterministically:

| Outcome Branch | Trigger in TLC Log | Exit / Verdict | Appended Fact, Detail & Next Action |
| --- | --- | --- | --- |
| **1. Pass (`exact_finite_domain` or `finite_model_bounded`)** | `Model checking completed. No error has been found.` | `0` / `established` | Appends `extends <base>` (+ `TlcCheckRecord` if requested). If `bounded_variable_count > 0`, `proof_scope.scope_kind = "bounded_model_check"`, `bounded: true` + `ask_human(review_constraints_or_scope)`—**never** treat as an unbounded proof; if `0`, `exact_algebraic_model`, `bounded: false`. |
| **2. Safety counterexample (`counterexample_refutation`)** | `Invariant Inv_<name> is violated.` | `1` / `refuted` | `finding.code = "tla_invariant_violated"`, `tlc_verdict = "counterexample_found"`. Appends final state `<subj>_ce` (`proposed`) for every exported subject, records full `trace_steps[]`, and suggests `verify --snapshot`, `plan-obs --test-cases --from-tla <handle>`, and `solve`. |
| **3. Deadlock (`deadlock_counterexample`)** | `Error: Deadlock reached.` | `1` / `refuted` | `finding.code = "tla_deadlock_reached"`, `tlc_verdict = "deadlock_found"`. Appends `<subj>_ce` as deadlock trace state, records `trace_steps[]`, and suggests `plan-obs --test-cases --from-tla <handle>` and `verify`. |
| **4. Liveness violation (`liveness_counterexample`)** | `Error: Temporal properties were violated.` (or `Error: Property Prop_<name> is violated.`) | `1` / `refuted` | `finding.code = "tla_liveness_violated"`, `tlc_verdict = "liveness_violated"`. Records full lasso `trace_steps[]` + `lasso_loop_start` / `lasso_stuttering`, appends `<subj>_ce`, and suggests `plan-obs --test-cases --from-tla <handle>`, `verify`, and `solve`. Strictly separated from safety violations. |
| **5. Bound exceeded (`bound_exceeded`)** | `Error: Invariant TypeOK is violated.` | `2` / `undetermined` | `finding.code = "tla_bound_exceeded"` (`applicability_satisfied: false`, `bounded: true`). Populates `exceeded_variables[]` with observed value vs declared/suggested bounds and emits a runnable `archsig tla export` command in `next_actions[]` preserving all existing `--bound`/`--param`/projection flags with widened bounds—**not** a design-rule refutation. |
