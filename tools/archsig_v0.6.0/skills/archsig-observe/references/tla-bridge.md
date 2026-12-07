# TLA+ (TLC) Round-Trip Bridge

## 1. Role of the Bridge

For `when`-guarded state transitions (`operation`) and concurrent interleaving reachability, export a TLA+ specification directly from the Unified IR with `archsig tla export`, then ingest TLC model-checking logs back into `.archmap` with `archsig tla ingest`.

- If TLA+ / Java / TLC is not installed locally, you can still run `tla export` to generate specifications or validate `tla ingest` against existing TLC logs (the `archsig` binary itself requires no Java runtime).

---

## 2. Detecting Guarded Transitions (`verify --all-words` -> `tla export`)

Running `--all-words` on a guarded `operation` does not silently apply polynomial closure; it returns `undetermined` (exit `2`) with `next_actions: [{action: "run_tla", ...}]`:

```sh
archsig verify --snapshot v0 --target SafeRules.safe_cap --all-words --entity ClaimSchema.Acct
# -> exit 2, code: "guarded_operation_requires_model_check"
```

---

## 3. Exporting TLA+ Specifications (`archsig tla export`)

Specify the target Law module with **`--law-module MODULE`** (distinct from the global `--law PATH` file flag). Bound the finite state space with `--bound FIELD=MIN..MAX` and `--param OP.ARG=MIN..MAX`.

```sh
archsig tla export \
  --law-module SafeRules \
  --snapshot v0 \
  --bound bal=0..12 \
  --param inc.d=1..4 \
  --out .archsig/tla/run1 \
  --create-parents --overwrite
```

- Deadlock checking (`CHECK_DEADLOCK TRUE`) is enabled by default; pass `--no-check-deadlock` (or `--check-deadlock false`) to disable it.
- Atomically writes `<Module>_<snap>.tla`, `<Module>_<snap>.cfg`, and `tla-mapping.json` under `--out DIR` (never overwrites symlinks).
- Supports `Z`, `Bool`, nullary finite `data` enums, `(expr : Type)` annotations, and non-recursive `view` expansions. Pass `--on h_sol_XXXXXX#0` to export from a `solve` candidate handle.
- Inputs containing unsupported constructs (e.g., parameterized `data`, recursive `view`, quantifiers, collections) return `unsupported` (exit `69`).

---

## 4. Ingesting TLC Logs (`archsig tla ingest`) and Preventing Over-Generalization

`archsig tla ingest` appends a `proposed` delta snapshot to `.archmap` containing the counterexample final state and (when `--record-entity` is set) 7 search metrics: `states_generated`, `distinct_states`, `depth`, `counterexample_length`, `deadlock_found`, `type_ok_violated`, and `bounded_variable_count`.

```sh
# Ingest a counterexample log (exit 1 / refuted)
archsig tla ingest \
  --mapping .archsig/tla/run1/tla-mapping.json \
  --tlc-log tlc-ce.log \
  --map maps/claim.archmap \
  --snapshot tla_ce \
  --record-entity ClaimSchema.TlcCheckRecord

# Re-verify the counterexample state
archsig verify --snapshot tla_ce --target SafeRules.safe_cap
```

- **Preventing over-generalization (`proof_scope.bounded`)**: When TLC passes under finite `--bound` / `--param` (`Model checking completed. No error has been found.`), `tla ingest` returns `verdict: "established"` (exit `0`) with **`proof_scope.scope_kind = "bounded_model_check"`** and **`proof_scope.bounded = true`**. Never treat a bounded pass as an unbounded proof.
- **Rejecting mismatched logs**: Logs that disagree with `tla-mapping.json` (`ir_digest` or variable mapping) are rejected before writing (exit `65`; unsupported format exit `69`).
