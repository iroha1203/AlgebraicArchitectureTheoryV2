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

> **What you will learn**: This page shows how to export numeric-guarded state transitions from ArchSig into TLA+ (TLC) and bring TLC results back into `.archmap` without maintaining two specs by hand. You will also learn how ArchSig keeps bounded model checks (`proof_scope.bounded = true`) strictly separate from unbounded proofs.

ArchSig includes an optional, language-independent, two-way bridge to **TLA+ (the TLC model checker)** via `archsig tla export` and `archsig tla ingest`. Core ArchSig commands never require Java or TLC, and both bridge commands run in pure Rust.

## 1. Four Core Guarantees

1. **Completely optional**: Everyday verification, repair search, impact analysis, and conflict triage work without Java or TLC.
2. **Unified DSL in, Unified DSL out**: The bridge reads only Unified DSL files (`*.atoms`, `*.law`, `*.archmap`, `archsig.workspace`, `archsig.lock`) and exchanges `.tla`, `.cfg`, `tla-mapping.json`, and TLC logs—independent of your codebase's language.
3. **Bounded checks stay bounded**: When TLC passes under explicit integer ranges (`--bound` / `--param`), ArchSig records `correspondence_kind = "finite_model_bounded"` and `proof_scope.bounded = true`. A bounded pass is never misrepresented as an unbounded universal proof.
4. **Fail-closed on gaps or bad logs**: Missing values, missing/conflicting/unused bounds, unsupported expressions, or malformed TLC logs fail cleanly with `archsig.response/1` and exit `64`, `65`, or `69` instead of silently approximating.

## 2. Automatic Handoff Detection

When you run `archsig verify --all-words`:
- **Unguarded polynomial operations** and **finite-control guarded operations** (`Bool`, finite nullary `data` enums, `Option`, and tuples) are decided directly inside ArchSig—no TLC needed.
- **`when`-guarded operations that depend on numeric or unbounded state** (such as `d >= 1` or `x > 0`) return `undetermined` (exit `2`, code `guarded_operation_requires_model_check`) with a ready-to-run `archsig tla export` command in `next_actions[]`.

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

- Pass `--law-module MODULE` to choose the Law module (separate from the global `--law PATH` file flag).
- Pass `--on <handle>#<index>` to export a candidate state computed by `archsig solve` directly as `Init`.
- Deadlock checking is **on by default** (`CHECK_DEADLOCK TRUE`). Disable it explicitly with `--no-check-deadlock` or `--check-deadlock false` (conflicting flags exit `64`).

### How Unified DSL Maps to TLA+

| ArchSig Element | TLA+ Output (`.tla` / `.cfg`) | Rules & Conditions |
| --- | --- | --- |
| Target `entity` scalar & finite-sum fields (`Z`, `Bool`, nullary finite `data` enum) | `VARIABLES`, `TypeOK` domain constraints | `Z` requires explicit `--bound FIELD=MIN..MAX` (out-of-range init, conflicting/unused bounds, or bounds on `Bool`/`data` exit `65`). `Bool` maps to `BOOLEAN`; nullary `data` maps to string sets (`{"Pending", "Paid"}`, not counted in `bounded_variable_count`). Other types exit `69`. Names colliding with TLA+ keywords or `vars`/`Spec`/`TypeOK`/`Init`/`Next`/module names are escaped automatically. |
| Target `snapshot`/`subject` (or `--on <handle>#<idx>`) | `Init` conjunction | Every target field must be `Known`. Any `missing` field exits `65` (never defaulted). |
| `operation` declarations in `--law-module` | `Action_<name>` and `Next == \/ Action_...` | `when` guards become preconditions, `x.f' = e;` becomes `f' = e`, and untouched fields become `UNCHANGED <<...>>`. Non-entity `Z` parameters require `--param OPERATION.PARAM=MIN..MAX`. Zero matching operations exit `65`. |
| `invariant required` declarations | `Inv_<name>` listed as `INVARIANT` in `.cfg` | Single-argument invariants on the target `entity` are supported (`when g { body }` becomes `(g => body)`). `TypeOK` is added automatically so out-of-range steps report `bound_exceeded` rather than a design-rule violation. |
| `invariant optional` declarations | Omitted from `.cfg`, listed in `excluded_optional_invariants` | Explicitly recorded as excluded in `tla-mapping.json`. |

### Supported Expressions & Atomic Writes

- **Supported**: `Bool`, `Z`, and nullary `data` constructors; type annotations `(expr : Z|Bool|DataEnum)`; `x.field`; operation parameters; non-recursive `view` expansion; unary `not`/`-`; binary `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`; `if c then t else e`; and parentheses.
- **Rejected fail-closed (exit `69`)**: `forall`/`exists`, `match`, `let`, recursive `view` calls, `in`, `rem`, `owned`, parameterized `data` constructors, and `Tuple`/`List`/`Set`/`Option`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text`.
- **Safe atomic publish**: `.tla`, `.cfg`, and `tla-mapping.json` are staged in a temp directory, synced (unless `--no-fsync`), and moved into place atomically. Writing over an existing `--out` without `--overwrite`, or writing through a symlink, exits `64`.

### Mapping Manifest (`archsig.tla-mapping/1`)

`tla-mapping.json` (`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`) stores `module`, `law_module`, `snapshot`, `subject`, `source_handle?`, `entity`, `source_origin_mode`, `correspondence_kind` (`"finite_model_bounded"` or `"exact_finite_domain"`), `bounded_variable_count`, `check_deadlock`, `digests` (`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`), `variables[]`, `actions[]`, `invariants[]`, `excluded_optional_invariants[]`, and `assumptions[]`.

## 4. Importing TLC Logs (`archsig tla ingest`)

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync]
```

`tla ingest` atomically appends a differential snapshot `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` to `TARGET_MAP.archmap` under `.archsig/write.lock`.

### Provenance Rules on Ingest

- **Never relabeled as `observed`**: TLC logs never masquerade as direct implementation readings. If `source_origin_mode` is `"specification"`, the ingested origin uses `Origin.mode = "specification"`; otherwise (`"proposed"` or `"observed"`) it uses `Origin.mode = "proposed"` (a `proposed` snapshot may extend an `observed` snapshot).
- **Acquisition method**: Always recorded with `Origin.kind = "runtime_observation"`. Files inside `workspace.root` get `@ "path:L1-L2"` anchors and `archsig.lock` entries; artifacts outside `workspace.root` are logged in `note` without writing invalid anchors.

### Five Correspondence Kinds

| `correspondence_kind` | TLC Verdict | Meaning |
| --- | --- | --- |
| `counterexample_refutation` | `counterexample_found` | A mapped `Inv_<name>` failed (on init or a transition). Writing the final trace state into `<subject>_ce` lets `archsig verify` independently re-derive `refuted`. |
| `deadlock_counterexample` | `deadlock_found` | `Error: Deadlock reached.` A reachable state has no enabled `operation` guard—kept distinct from single-state invariant violations. |
| `bound_exceeded` | `bound_exceeded` | `Error: Invariant TypeOK is violated.` Your `--bound` was too narrow for a transition; this is a bound limit, not a rule violation. |
| `finite_model_bounded` | `bounded_pass` | `bounded_variable_count > 0` and TLC finished with `0 states left on queue` and no errors. Sets `proof_scope.bounded = true`. |
| `exact_finite_domain` | `exact_finite_pass` | `bounded_variable_count == 0` (every variable and parameter is naturally finite, such as `Bool` or enums) and TLC finished error-free. |

### Raw Metrics Without Conclusion Injection (`--record-entity`)

1. **Counterexample final-state reconstruction**: On `counterexample_found`, `deadlock_found`, or `bound_exceeded`, `tla ingest` maps the final TLA+ state back via `tla-mapping.json` into raw field values on `<subject>_ce`. Running `archsig verify --snapshot <NEW_SNAP_ID>` then independently re-derives `refuted` from the original Law.
2. **7 raw TLC metrics (`--record-entity`)**: Instead of writing conclusion flags into `.archmap`, ArchSig records only 7 raw measurements: `states_generated: Z`, `distinct_states: Z`, `depth: Z`, `counterexample_length: Z`, `deadlock_found: Bool`, `type_ok_violated: Bool`, and `bounded_variable_count: Z`. Your Law rules decide bounded survival (`distinct_states > 0 and counterexample_length == 0 and not deadlock_found and not type_ok_violated`) versus full finite exhaustion (`bounded_variable_count == 0`).
3. **Strict log validation**: Mismatched module headers, unmapped invariant failures, concatenated logs, non-zero remaining queue states on pass, empty trace state blocks, inconsistent `bounded_variable_count`, or `<subject>_ce` collisions exit `65` (`invalid`). Unsupported `tla-mapping.json` `format`/`semantics` versions exit `69` (`unsupported`).

## 5. End-to-End Round-Trip Example

```sh
# 1. Export guarded operations with explicit integer bounds
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 \
  --out .archsig/tla/v0 --create-parents --overwrite

# 2. Run TLC on the generated module and save stdout to tlc.log
#    (e.g. java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -config SafeRules.cfg SafeRules.tla > tlc.log)

# 3. Import TLC results back into ArchMap and re-verify
archsig tla ingest \
  --mapping .archsig/tla/v0/tla-mapping.json \
  --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0

archsig verify --snapshot tla_v0 -H
```
