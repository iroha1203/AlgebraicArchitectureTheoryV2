---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "TLA+ Bridge — ArchSig v0.6.0"
heading: "TLA+ (TLC) Bidirectional Bridge"
eyebrow: "DOCS // TLA+ BRIDGE"
description: "Bidirectional round-trip between ArchSig Unified DSL and TLA+ / TLC: archsig tla export, archsig.tla-mapping/1, archsig tla ingest, 5 correspondence kinds, and bounded proof discipline."
order: 214
llmsLabel: "ArchSig Docs: TLA+ Bridge (EN)"
---

ArchSig provides an optional, language-independent, bidirectional bridge to **TLA+ (TLC model checker)** through `archsig tla export` and `archsig tla ingest`. Standalone ArchSig verification does not require Java or TLC, and both `tla export` and `tla ingest` are implemented in pure Rust.

## 1. Position & Core Invariants

1. **Optional downstream layer**: Core rule checks, repair synthesis, impact analysis, and conflict triage never require TLA+ or Java.
2. **Unified DSL in, Unified DSL out**: The bridge operates strictly over Unified DSL inputs (`*.atoms`, `*.law`, `*.archmap`, `archsig.workspace`, `archsig.lock`), generated TLA+ specs (`.tla`, `.cfg`), `tla-mapping.json`, and TLC logs—independent of implementation language.
3. **Strict separation of bounded checks from unbounded proofs**: A TLC pass under explicit integer bounds (`--bound` / `--param`) records `correspondence_kind = "finite_model_bounded"` and `proof_scope.bounded = true`, and is never promoted to an unbounded universal proof.
4. **Fail-closed on unsupported syntax or incomplete logs**: Missing fields, missing/conflicting/unused bounds, unsupported types/expressions, or malformed TLC logs are rejected with `archsig.response/1` and explicit exit codes (`64` / `65` / `69`) rather than silently approximated.

## 2. Automatic Handoff Detection

When you run `archsig verify --all-words`:
- **Unguarded polynomial operations** and **finite-control guarded operations** (`Bool`, finite nullary `data` enums, `Option`, and tuples) are decided directly inside ArchSig without TLC.
- **`when`-guarded operations depending on numeric/unbounded state** (e.g., `d >= 1` or `x > 0`) return `undetermined` (exit `2`, code `guarded_operation_requires_model_check`) with a ready-to-run `archsig tla export` suggestion in `next_actions[]`.

## 3. Exporting to TLA+ (`archsig tla export`)

```sh
archsig tla export \
  [--workspace FILE] [--root DIR] [--schema PATH ...] [--law PATH ...] [--map PATH ...] \
  --law-module MODULE \
  { [--snapshot SNAPSHOT_ID] [--subject SUBJECT_ID] | --on HANDLE#INDEX } \
  [--module TLA_MODULE_NAME] \
  [--bound FIELD=MIN..MAX ...] [--param OPERATION.PARAM=MIN..MAX ...] \
  [--check-deadlock true|false | --no-check-deadlock] \
  --out OUTPUT_DIR [--create-parents] [--overwrite] [--no-fsync]
```

- Use `--law-module MODULE` to name the target Law module (distinct from the global `--law PATH` file flag).
- Pass `--on <handle>#<index>` to export a candidate repair state synthesized by `archsig solve` directly as the initial predicate `Init`.
- Deadlock checking is **enabled by default** (`CHECK_DEADLOCK TRUE`). Disable it explicitly with `--no-check-deadlock` or `--check-deadlock false` (combining conflicting flags exits `64`).

### Structural Mapping (`Unified DSL -> TLA+`)

| ArchSig Element | TLA+ Output (`.tla` / `.cfg`) | Rules & Conditions |
| --- | --- | --- |
| Target `entity` scalar & finite-sum fields (`Z`, `Bool`, nullary finite `data` enum) | `VARIABLES`, `TypeOK` domain constraints | `Z` requires explicit `--bound FIELD=MIN..MAX` (out-of-range init, conflicting/unused bounds, or bounds on `Bool`/`data` exit `65`). `Bool` maps to `BOOLEAN`; nullary `data` maps to constructor string sets (`{"Pending", "Paid"}`, not counted in `bounded_variable_count`). Other types exit `69`. Identifiers colliding with TLA+ keywords or `vars`/`Spec`/`TypeOK`/`Init`/`Next`/module names are automatically escaped. |
| Target `snapshot`/`subject` (or `--on <handle>#<idx>`) | `Init` conjunction | Every target field must be `Known`. Any `missing` field exits `65` (never defaulted). |
| `operation` declarations in `--law-module` | `Action_<name>` and `Next == \/ Action_...` | `when` guards become preconditions, `x.f' = e;` becomes `f' = e`, and unmentioned fields become `UNCHANGED <<...>>`. Non-entity `Z` parameters require `--param OPERATION.PARAM=MIN..MAX`. Zero matching operations exit `65`. |
| `invariant required` declarations | `Inv_<name>` registered as `INVARIANT` in `.cfg` | Single-argument invariants on the target `entity` are supported (`when g { body }` maps to `(g => body)`). `TypeOK` is automatically registered so out-of-bound transitions are separated as `bound_exceeded` rather than design-rule refutations. |
| `invariant optional` declarations | Excluded from `.cfg`, listed in `excluded_optional_invariants` | Explicitly recorded as excluded in `tla-mapping.json`. |

### Supported Expression Subset & Atomic Publishing

- **Supported**: `Bool` / `Z` / nullary `data` constructors, type annotations `(expr : Z|Bool|DataEnum)`, `x.field`, operation parameters, non-recursive `view` expansion, unary `not`/`-`, binary `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`, `if c then t else e`, and parentheses.
- **Rejected fail-closed (exit `69`)**: `forall`/`exists`, `match`, `let`, recursive `view` calls, `in`, `rem`, `owned`, parameterized `data` constructors, and `Tuple`/`List`/`Set`/`Option`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text`.
- **Atomic write & symlink protection**: `.tla`, `.cfg`, and `tla-mapping.json` are staged to a temporary directory, synced (unless `--no-fsync`), and published atomically. Existing `--out` without `--overwrite` and symlink targets are rejected with exit `64`.

### Mapping Manifest (`archsig.tla-mapping/1`)

`tla-mapping.json` (`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`) records `module`, `law_module`, `snapshot`, `subject`, `source_handle?`, `entity`, `source_origin_mode`, `correspondence_kind` (`"finite_model_bounded"` or `"exact_finite_domain"`), `bounded_variable_count`, `check_deadlock`, `digests` (`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`), `variables[]`, `actions[]`, `invariants[]`, `excluded_optional_invariants[]`, and `assumptions[]`.

## 4. Ingesting TLC Logs (`archsig tla ingest`)

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync]
```

`tla ingest` atomically appends a canonical differential snapshot `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` to `TARGET_MAP.archmap` under `.archsig/write.lock`.

### Provenance Discipline on Ingest

- **Never relabeled as `observed`**: TLC execution logs do not mutate implementation-code provenance. If `source_origin_mode` is `"specification"`, the ingested origin uses `Origin.mode = "specification"`; otherwise (`"proposed"` or `"observed"`) it uses `Origin.mode = "proposed"` (a `proposed` snapshot may legally `extends` an `observed` snapshot).
- **Acquisition method**: Always recorded with `Origin.kind = "runtime_observation"`. Files under `workspace.root` receive `@ "path:L1-L2"` anchors and `archsig.lock` entries; artifacts under the workspace directory outside `workspace.root` are recorded in `note` without writing invalid anchors.

### Five Correspondence Kinds

| `correspondence_kind` | TLC Verdict | Meaning |
| --- | --- | --- |
| `counterexample_refutation` | `counterexample_found` | A mapped `Inv_<name>` was violated (transition or initial state). Reversing the final trace state into `<subject>_ce` lets `archsig verify` independently re-derive `refuted`. |
| `deadlock_counterexample` | `deadlock_found` | `Error: Deadlock reached.` No `operation` guard holds in a reachable state—strictly separated from single-state invariant violation. |
| `bound_exceeded` | `bound_exceeded` | `Error: Invariant TypeOK is violated.` Indicates `--bound` was too narrow for a transition, not a violation of your design rules. |
| `finite_model_bounded` | `bounded_pass` | `bounded_variable_count > 0` and TLC finished with `0 states left on queue` and no errors. Sets `proof_scope.bounded = true`. |
| `exact_finite_domain` | `exact_finite_pass` | `bounded_variable_count == 0` (all variables and parameters are naturally finite such as `Bool`/enums) and TLC finished error-free. |

### Conclusion-Injection-Free Ingestion (`--record-entity`)

1. **Counterexample final-state reconstruction**: On `counterexample_found`, `deadlock_found`, or `bound_exceeded`, `tla ingest` maps the final TLA+ state variables back via `tla-mapping.json` into raw field values on `<subject>_ce`. Running `archsig verify --snapshot <NEW_SNAP_ID>` then independently re-derives `refuted` from the original Law rules.
2. **Raw TLC metrics (`--record-entity`)**: Rather than injecting conclusion flags into `.archmap`, ArchSig records only 7 raw observed metrics: `states_generated: Z`, `distinct_states: Z`, `depth: Z`, `counterexample_length: Z`, `deadlock_found: Bool`, `type_ok_violated: Bool`, and `bounded_variable_count: Z`. Your Law rules then compute bounded survival (`distinct_states > 0 and counterexample_length == 0 and not deadlock_found and not type_ok_violated`) versus unbounded exhaustion (`bounded_variable_count == 0`), preventing bounded passes from being silently promoted to unbounded proofs.
3. **Fail-closed log validation**: Mismatched module headers, unmapped invariant violations, concatenated logs, non-zero remaining queue states on pass, empty trace state blocks, inconsistent `bounded_variable_count`, or `<subject>_ce` collisions exit `65` (`invalid`). Unsupported `tla-mapping.json` `format`/`semantics` versions exit `69` (`unsupported`).

## 5. End-to-End Round-Trip Example

```sh
# 1. Export guarded operations with explicit integer bounds
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 \
  --out .archsig/tla/v0 --create-parents --overwrite

# 2. Run TLC on the generated module and save stdout to tlc.log
#    (e.g. java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -config SafeRules.cfg SafeRules.tla > tlc.log)

# 3. Ingest TLC log back into ArchMap and re-verify
archsig tla ingest \
  --mapping .archsig/tla/v0/tla-mapping.json \
  --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0

archsig verify --snapshot tla_v0 -H
```
