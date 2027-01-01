---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "TLA+ Bridge — ArchSig v0.6.1"
heading: "TLA+ (TLC) Bidirectional Bridge"
eyebrow: "DOCS // TLA+ BRIDGE"
description: "Bidirectional round-trip between ArchSig Unified DSL and TLA+ / TLC: archsig tla export, archsig.tla-mapping/1, archsig tla ingest, 6 correspondence kinds (including liveness & bound diagnostics), and bounded proof discipline."
order: 214
llmsLabel: "ArchSig Docs: TLA+ Bridge (EN)"
---

> **What you will learn**: This page shows how to export numeric-guarded state transitions (including multi-entity / multi-subject interleavings and liveness properties) from ArchSig into TLA+ (TLC) and bring 6-outcome TLC results back into `.archmap`—and derive regression tests with `--from-tla`—without maintaining two specs by hand.

ArchSig includes an optional, language-independent, two-way bridge to **TLA+ (the TLC model checker)** via `archsig tla export` and `archsig tla ingest`. Core ArchSig commands never require Java or TLC, and both bridge commands run in pure Rust.

## 1. Four Core Guarantees

1. **Completely optional**: Everyday verification, repair search, impact analysis, and conflict triage work without Java or TLC.
2. **Unified DSL in, Unified DSL out**: The bridge reads only Unified DSL files (`*.atoms`, `*.law`, `*.archmap`, `archsig.workspace`, `archsig.lock`) and exchanges `.tla`, `.cfg`, `tla-mapping.json`, and TLC logs—independent of your codebase's language. TLA+-specific temporal/fairness/state-constraint controls live strictly on CLI flags, never polluting the Unified DSL.
3. **Bounded checks stay bounded**: When TLC passes under explicit integer ranges (`--bound` / `--param`), ArchSig records `correspondence_kind = "finite_model_bounded"` and `proof_scope.bounded = true`. A bounded pass is never misrepresented as an unbounded universal proof.
4. **Fail-closed on gaps or bad logs**: Missing values, missing/conflicting/unused bounds, unsupported expressions, tampered mappings, or malformed TLC logs fail cleanly with `archsig.response/1` and exit `64`, `65`, or `69` instead of silently approximating.

## 2. Automatic Handoff Detection

When you run `archsig verify --all-words`:
- **Unguarded polynomial operations** and **finite-control guarded operations** (`Bool`, finite nullary `data` enums, `Option`, and tuples) are decided directly inside ArchSig—no TLC needed.
- **`when`-guarded operations that depend on numeric or unbounded state** (such as `d >= 1` or `x > 0`) return `undetermined` (exit `2`, code `guarded_operation_requires_model_check`) with a ready-to-run `archsig tla export` command in `next_actions[]`.

## 3. Exporting to TLA+ (`archsig tla export`)

```sh
archsig tla export \
  [--workspace FILE] [--root DIR] [--schema PATH ...] [--law PATH ...] [--map PATH ...] \
  [--law-module MODULE] \
  { [--snapshot SNAPSHOT_ID] [--subject SUBJECT_ID ...] | --on HANDLE[#INDEX] } \
  [--from-mapping PATH/tla-mapping.json] \
  [--module TLA_MODULE_NAME] \
  [--bound KEY=MIN..MAX ...] [--param OPERATION.PARAM=MIN..MAX ...] \
  [--op OPERATION ...] [--state-constraint VIEW ...] \
  [--eventually VIEW ... [--fairness weak|strong|none]] \
  [--check-deadlock true|false | --no-check-deadlock] \
  --out OUTPUT_DIR [--create-parents] [--overwrite] [--no-fsync]
```

- Pass `--law-module MODULE` to choose the Law module (separate from the global `--law PATH` file flag; optional when using `--from-mapping` or a minimal realization `--on` handle).
- Pass `--on <handle>#<index>` to export a `solve` repair candidate or `plan-obs --from-trace` minimal linear realization directly as `Init`.
- Pass `--from-mapping <tla-mapping.json>` to inherit previous export settings (`--law-module`, `--snapshot`/`--on`, `--subject`, `--bound`, `--param`, `--op`, `--state-constraint`, `--eventually`/`--fairness`, `--check-deadlock`) and override only what changed.
- Deadlock checking is **on by default** (`CHECK_DEADLOCK TRUE`). Disable it explicitly with `--no-check-deadlock` or `--check-deadlock false` (conflicting flags exit `64`).

### How Unified DSL Maps to TLA+

| ArchSig Element | TLA+ Output (`.tla` / `.cfg`) | Rules & Conditions |
| --- | --- | --- |
| Target `entity` (single or multi-entity / multi-subject) scalar, finite-sum & 1-level `Option<T>` fields (`Z`, `Bool`, nullary finite `data` enum, `Option<Z\|Bool\|DataEnum>`) | Non-colliding `VARIABLES`, `TypeOK` domain constraints | `Z` and `Option<Z>` require explicit `--bound KEY=MIN..MAX` (`KEY` accepts `subject.field`, `Schema.Entity.field`, `Entity.field`, or `field`). All missing bounds are reported together with example flags. `Option<T>` maps to `[tag \|-> "None"]` / `[tag \|-> "Some", val \|-> v]`. Multi-subject fields use `{subject}_{field}`. Unsupported types (`Q`, `Fp`, `Text`, nested `Option`, `List`, `Set`, `Map`, `Ref`, `Owned`, `Tuple`) exit `69`. |
| Target `snapshot`/`--subject ...` (or `--on <handle>#<idx>`) | `Init` conjunction | Every selected subject's target fields must be `Known`. Any `missing` field exits `65` (never defaulted). |
| `operation` declarations in `--law-module` (filterable via `--op <OP>...`) | `Action_<name>` (or `Action_<name>_<s1>...`) and `Next == \/ Action_...` | Supports single- and multi-entity operations and multi-subject interleavings. `when` guards become preconditions, `x.f' = e;` becomes next-state equations, untouched fields become `UNCHANGED <<...>>`. Non-entity `Z`/`Option<Z>` parameters require `--param OPERATION.PARAM=MIN..MAX`. |
| `invariant required` declarations | `Inv_<name>` listed as `INVARIANT` in `.cfg` | Supports single- or multi-entity invariants (expanded over selected subject tuples; `when g { body }` becomes `(g => body)`). `TypeOK` is added automatically so out-of-range transitions report `bound_exceeded` instead of a rule violation. |
| `invariant optional` declarations | Omitted from `.cfg`, listed in `excluded_optional_invariants` | Explicitly recorded as excluded in `tla-mapping.json`. |
| Projection flags `--state-constraint <VIEW>` and `--eventually <VIEW>` + `--fairness weak\|strong\|none` | `StateConstraint_<view>` (`CONSTRAINT`), `Prop_<view> == <>(...)` (`SPECIFICATION Spec` + `PROPERTY`) | Accepts `Bool`-returning entity-only `view`s. Default fairness for `--eventually` is `weak` (`WF_vars(Next)`); `strong` emits `SF_vars(Next)`; `none` omits fairness. Passing `--fairness` without `--eventually` exits `64`. |

### Supported Expressions & Atomic Writes

- **Supported**: `Bool`, `Z`, nullary `data` constructors, `none`/`some(e)`; type annotations `(expr : Type)`; `x.field`; operation parameters; non-recursive `view` expansion (including multi-entity views); unary `not`/`-`; binary `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`; Euclidean remainder `rem(e, m)` (`(e) % m`); local `let x = e in b` (`LET x == e IN b`); `if c then t else e`; and ordered `match e { ... }` (compiled with preceding-arm negations to preserve first-match semantics).
- **Rejected fail-closed (exit `69`)**: `forall`/`exists`, recursive or unsupported `view` calls, `in`, `owned`, `sum`/`count`, parameterized `data` constructors, and `Tuple`/`List`/`Set`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text`/`Option<Q>`/`Option<Option<T>>`.
- **Safe atomic publish & tamper digests**: `.tla` (embedding `archsig_mapping_digest`), `.cfg`, and `tla-mapping.json` are staged in a temp directory, synced (unless `--no-fsync`), and moved into place atomically. Writing over an existing `--out` without `--overwrite` exits `64`; symlinks exit `65` (`symlink_rejected`).

### Mapping Manifest (`archsig.tla-mapping/1`)

`tla-mapping.json` (`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`) stores `module`, `law_module`, `snapshot`, `subject`, `subjects[]?`, `source_handle?`, `entity`, `source_origin_mode`, `correspondence_kind` (`"finite_model_bounded"` or `"exact_finite_domain"`), `bounded_variable_count`, `check_deadlock`, `fairness?`, `digests` (`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`), `variables[]`, `actions[]`, `invariants[]`, `state_constraints[]?`, `properties[]?`, `selected_ops[]?`, `param_bounds?`, `excluded_optional_invariants[]`, and `assumptions[]`.

## 4. Importing TLC Logs (`archsig tla ingest`)

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync] [-H]
```

`tla ingest` atomically appends a differential snapshot `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` to `TARGET_MAP.archmap` under `.archsig/write.lock`.

### Provenance Rules on Ingest

- **Never relabeled as `observed`**: TLC logs never masquerade as direct implementation readings. If `source_origin_mode` is `"specification"`, the ingested origin uses `Origin.mode = "specification"`; otherwise (`"proposed"` or `"observed"`) it uses `Origin.mode = "proposed"` (a `proposed` snapshot may extend an `observed` snapshot).
- **Acquisition method**: Always recorded with `Origin.kind = "runtime_observation"`. Files under `workspace.root` or the workspace directory are accepted (symlinks and out-of-workspace paths exit `65`); anchors are written when under `workspace.root` and otherwise logged in `note`.

### Six Correspondence Kinds

| `correspondence_kind` | TLC Verdict | Exit | Meaning |
| --- | --- | ---: | --- |
| `counterexample_refutation` | `counterexample_found` | `1` | A mapped `Inv_<name>` failed (`tla_invariant_violated`). Writing the final state into `<subject>_ce` lets `archsig verify` independently re-derive `refuted`. |
| `deadlock_counterexample` | `deadlock_found` | `1` | `Error: Deadlock reached.` (`tla_deadlock_reached`). A reachable state has no enabled `operation` guard—kept distinct from single-state invariant violations. |
| `liveness_counterexample` | `liveness_violated` | `1` | Temporal property violation (`tla_liveness_violated`) with lasso trace (`Back to state <K>` / `Stuttering`) preserved cleanly separately from safety, deadlock, and bound errors. |
| `bound_exceeded` | `bound_exceeded` | `2` | `Error: Invariant TypeOK is violated.` (`tla_bound_exceeded`). Records `exceeded_variables[]` in `finding.detail` and suggests a widened `archsig tla export` command in `next_actions[]`. |
| `finite_model_bounded` | `bounded_pass` | `0` | `bounded_variable_count > 0` and TLC finished with `0 states left on queue` and no errors. Sets `proof_scope.bounded = true`. |
| `exact_finite_domain` | `exact_finite_pass` | `0` | `bounded_variable_count == 0` (every variable and parameter is naturally finite, such as `Bool` or enums) and TLC finished error-free (`proof_scope.bounded = false`). |

### Structured Timelines, Regression Tests & Raw Metrics (`--record-entity`)

1. **Counterexample final-state reconstruction & full `trace_steps[]` timeline**: On safety, deadlock, liveness, or bound failures, `tla ingest` maps the final TLA+ state (including `Option<T>` records across multiple subjects) back into `<subject>_ce` (auto-numbering `_ce_2` on collision), stores every step and lasso loop detail in `trace_steps[]` (rendered as a readable `Timeline` under `-H`), and outputs actionable `next_actions[]` for `archsig verify`, `archsig plan-obs --test-cases --from-tla <handle>` (generating reproducible regression test specs), and `archsig solve`.
2. **7 raw TLC metrics (`--record-entity`)**: Instead of writing conclusion flags into `.archmap`, ArchSig records only 7 raw measurements: `states_generated: Z`, `distinct_states: Z`, `depth: Z`, `counterexample_length: Z`, `deadlock_found: Bool`, `type_ok_violated: Bool`, and `bounded_variable_count: Z`. Your Law rules decide bounded survival versus full finite exhaustion (`bounded_variable_count == 0`).
3. **Strict cryptographic & log validation**: Tampered `archsig_mapping_digest` or adjacent `.tla`/`.cfg` mismatches, mismatched module headers, unmapped invariant/property failures, invalid lasso targets, concatenated logs, non-zero remaining queue states on pass, empty trace blocks, or inconsistent `bounded_variable_count` exit `65` (`invalid`). Unsupported `tla-mapping.json` `format`/`semantics` versions exit `69` (`unsupported`).

## 5. End-to-End Round-Trip Example

```sh
# 1. Export guarded operations with explicit integer bounds (and optional liveness check)
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 \
  --out .archsig/tla/v0 --create-parents --overwrite

# 2. Run TLC on the generated module and save stdout to tlc.log
#    (e.g. java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -config SafeRules.cfg SafeRules.tla > tlc.log)

# 3. Import TLC results back into ArchMap, inspect timeline, re-verify, and derive regression tests
archsig tla ingest \
  --mapping .archsig/tla/v0/tla-mapping.json \
  --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0 -H

archsig verify --snapshot tla_v0 -H
archsig plan-obs --test-cases --from-tla <h_tla_...> -H
```
