# TLA+ (TLC) Round-Trip Bridge

For `when`-guarded state transitions (`operation`) and concurrent interleaving reachability, export a TLA+ specification from the Unified IR with `archsig tla export`, run TLC externally, and ingest TLC results back into `.archmap` with `archsig tla ingest`. The `archsig` binary itself requires no Java runtime.

## 1. Detecting Guarded Transitions and Exportable Subset

Running `verify --all-words` on an `operation` whose `when` guard or control branch depends on numeric or unbounded values (e.g., `x > 0`, `d >= 1`) fails closed with `undetermined` (exit `2`, code `guarded_operation_requires_model_check`) and suggests `run_tla` (`tla export`), whereas purely finite-control guards (`Bool`/finite `data` enums with polynomial numeric updates) are decided directly by `verify --all-words`. Before exporting to TLA+, confirm your target module satisfies the exportable subset (violations stop cleanly with exit `65` or `69`):

| Item | Exportable Requirement | Failure Code / Exit |
| --- | --- | --- |
| Operations & target entity | `--law-module` must define `>= 1` `operation`; all ops and `invariant required` declarations must target **one entity type** with 1 entity arg (`invariant optional` is logged in `excluded_optional_invariants`) | `missing_operations` (`65`), `ambiguous_target_entity` / `unsupported_operation` / `unsupported_invariant` (`69`) |
| Field & op parameter types | Only `Z`, `Bool`, and nullary finite `data` enums. Disallowed: `Q`, `Fp`, `Text`, `Option`, `List`, `Set`, `Map`, `Ref`, `Owned`, `Tuple`, `Fn`, parameterized `data` | `unsupported_field_type` / `unsupported_param_type` (`69`) |
| Initial snapshot state | Every field of the target subject (or `--on HANDLE#IDX`) must be `Known` (`missing` is never defaulted) | `unobserved_field` (`65`) |
| Finite bounds | Every `Z` field requires `--bound FIELD=MIN..MAX` (with init inside `[MIN, MAX]`); every `Z` op param requires strict `--param op.arg=MIN..MAX` (`--bound`/`--param` on `Bool`/enum rejected) | `missing_bound` / `init_out_of_bound` / `missing_param_bound` (`65`) |
| Expressions | `Bool`/`Z`/nullary enum literals, `(expr : Type)`, `x.field`, op params, non-recursive `view`, unary `not`/`-`, binary `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`, `if ... then ... else ...` | Rejected (`69`): `forall`/`exists`/`match`/`let`/`rem`/`in`/`owned`/comprehensions/nested field access |

## 2. Exporting (`archsig tla export`)

```sh
archsig tla export \
  --workspace "$work/ws/archsig.workspace" \
  --law-module SafeRules \
  --snapshot v0 \
  --bound bal=0..12 \
  --param inc.d=1..4 \
  --out "$work/ws/.archsig/tla/run1" \
  --create-parents --overwrite
```

- Pass `--law-module MOD` (not the global `--law PATH` file flag). Use `--subject ID` when the snapshot has multiple subjects of the target entity, or `--on <solve_handle>#0` to export from a `solve` candidate instead of `--snapshot`.
- Deadlock checking (`CHECK_DEADLOCK TRUE`) defaults to `true`; disable with `--no-check-deadlock` or `--check-deadlock false` (combining both returns exit `64`).
- Writes `<Module>_<snap>.tla`, `<Module>_<snap>.cfg`, and `tla-mapping.json` (`format: "archsig.tla-mapping/1"`) atomically into `--out`. Missing parent dirs fail (`64`) unless `--create-parents` is given; existing `--out` fails (`64`) unless `--overwrite` is set; symlinks are always rejected.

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

- TLC exits non-zero when it discovers an invariant counterexample, deadlock, or `TypeOK` bound violation. Always proceed to `archsig tla ingest` afterward so ArchSig parses and classifies the log formally.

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

## 5. Ingesting Results and Handling All 4 Outcome Branches (`archsig tla ingest`)

```sh
archsig tla ingest \
  --workspace "$work/ws/archsig.workspace" \
  --mapping "$tlc_dir/tla-mapping.json" \
  --tlc-log "$tlc_dir/tlc.log" \
  --map maps/claim.archmap \
  --snapshot tla_run1 \
  --record-entity ClaimSchema.TlcCheckRecord \
  [--record-subject rec_run1]
```

(`tla ingest` is disallowed under `--locked`.) Handle all 4 outcome branches deterministically:

| Outcome Branch | Trigger in TLC Log | Exit / Verdict | Appended Fact & Next Action |
| --- | --- | --- | --- |
| **1. Pass (`exact_finite_domain` or `bounded_pass`)** | `Model checking completed. No error has been found.` | `0` / `established` | Appends `extends <base>` (+ `TlcCheckRecord` if requested). If `bounded_variable_count > 0`, `proof_scope.scope_kind = "bounded_model_check"`, `bounded: true` + `ask_human(review_constraints_or_scope)`—**never** treat as an unbounded proof; if `0`, `exact_algebraic_model`, `bounded: false`. |
| **2. Invariant counterexample (`counterexample_refutation`)** | `Invariant Inv_<name> is violated.` | `1` / `refuted` | `finding.code = "tla_invariant_violated"`. Appends final state `<subj>_ce` (`proposed`) and suggests `archsig verify --snapshot <snap>` to independently verify violation against original Law. |
| **3. Deadlock (`deadlock_counterexample`)** | `Error: Deadlock reached.` | `1` / `refuted` | `finding.code = "tla_deadlock_reached"`. Appends `<subj>_ce` as deadlock trace state (kept distinct from single-state invariant violation). |
| **4. Bound exceeded (`bound_exceeded`)** | `Error: Invariant TypeOK is violated.` | `2` / `undetermined` | `finding.code = "tla_bound_exceeded"` (`applicability_satisfied: false`, `bounded: true`). Widen `--bound FIELD=MIN..MAX` and re-export—**not** a design-rule refutation. |
