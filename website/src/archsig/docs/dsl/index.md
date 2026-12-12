---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Unified DSL & I/O — ArchSig v0.6.0"
heading: "Unified DSL & I/O Specification"
eyebrow: "DOCS // UNIFIED DSL"
description: "Complete syntax and contract for ArchSig v0.6.0: archsig.workspace, .atoms, .law (all 7 primitives), .archmap, archsig.lock, archsig.response/1, and all 10 exit codes."
order: 212
llmsLabel: "ArchSig Docs: Unified DSL & I/O (EN)"
---

ArchSig v0.6.0 replaces legacy JSON inputs and manual digest authoring with a single **Unified DSL** across all input files and a single deterministic **Response Envelope (`archsig.response/1`)** across all 16 commands.

## 1. Five Unified DSL File Roles

| File | Contents | Maintained By |
| --- | --- | --- |
| `archsig.workspace` | Repository `root`, explicit `schemas` / `laws` / `maps` lists, optional `default_snapshot`, `limit KEY = N;` overrides | Human / AI (`archsig init`) |
| `*.atoms` | `schema`: `entity`, `arrow`, `data`, `align` (non-empty description strings required) | Human / AI |
| `*.law` | `law`: 7 orthogonal primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) | Human / AI |
| `*.archmap` | `origin`, `snapshot` (`subject` / `update` / `remove` / `complete` / `candidate`), `interpretation`, `trace` | AI (`archsig record`) / Human |
| `archsig.lock` | Canonical schema digests, file SHA-256, 0-based `byte_span start..end`, `excerpt_digest` | **CLI-managed only** |

All input files are UTF-8 (without BOM). JSON syntax inputs are rejected with exit `65`. Line comments (`// ...`) are discarded on format, while doc comments (`/// ...`) attached immediately before declarations are preserved idempotently by `archsig fmt` and `archsig record`.

### Exact Numeric Domains & Lexical Guards

- **Exact numeric types**: Arbitrary-precision integers `Z`, exact rationals `Q` (`3/2`; integer literals adapt to `Q` when `Q` is expected), and prime finite fields `Fp(p)` (`2 mod 7`, `p` prime).
- **Rejected literals (exit `65`)**: Floating-point literals (`1.5`, `1e-3`), `-0`, `-0/k`, `1/0`, leading zeros (`01`), and composite `mod` moduli.
- **Identifier separation**: Types, modules, and constructors use `UpperIdent` (`[A-Z]...`); fields, variables, declarations, and snapshot/subject IDs use `LowerIdent` (`[a-z]...`).
- **Conclusion-injection guard (exit `65`)**: Verdict/diagnostic identifiers (`is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal`, `cohomology`, `syzygy`, etc.) are rejected in `.atoms` and `.archmap` (domain identifiers like `is_valid` and `type_ok_violated` are allowed). Modifying a `fix`ed field inside `allow` is likewise rejected as `conclusion_injection`.

## 2. Workspace Declaration (`archsig.workspace`)

```text
workspace BillingAudit {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws    ["laws/billing.law"];
  maps    ["maps/billing.archmap"];
  default_snapshot v2;
  limit max_buchberger_pairs = 4096;
  limit max_safe_scheme_word_length = 16;
}
```

- `root` resolves all `@ "rel/path:L1-L2"` anchors (1-based inclusive line ranges; absolute paths and `..` are rejected).
- When `default_snapshot` is omitted, ArchSig selects the unique maximal snapshot in the `extends` DAG, or returns `ambiguous_default_snapshot` (exit `64`) if multiple tips exist.

## 3. Schema DSL (`*.atoms`)

Schemas declare code-independent types with mandatory human-readable descriptions:

- **Scalar types**: `Unit`, `Bool`, `Text`, `Z`, `Q`, `Fp(p)`
- **Algebraic data types**: `data` enums and tagged variants (positive self-recursion only)
- **Containers**: `Option<T>`, `List<T>`, `Set<T>`, `Map<K, V>` (finite/ref keys), tuples `(T1, T2)`
- **Structural references**: `Ref<E>`, `Owned<E, self>` / `Owned<E, parent>`, and directed `arrow` edges (with `from` / `to` endpoints)

```text
schema Billing "Billing domain vocabulary" {
  data InvoiceStatus "Invoice lifecycle state" {
    Draft "Editable draft";
    Issued "Finalized invoice";
  }

  entity Invoice "Customer invoice record" {
    status: InvoiceStatus "Current lifecycle state";
    subtotal: Z "Pre-discount subtotal in cents";
    discount: Z "Applied discount in cents";
    total: Z "Final payable total in cents";
  }
}
```

## 4. Law DSL (`*.law`) — All 7 Primitives

Every architecture rule, boundary, transition, repair space, alignment, and rollout is expressed using **7 orthogonal primitives**:

| # | Primitive | Role & Key Clauses |
| ---: | --- | --- |
| 1 | `view` | Pure derived expression (`match`, `forall`, `exists`, arithmetic, helper lookups) with optional `observe_cost` |
| 2 | `expose` | Public boundary (`reads`, `optional_reads ... cost`, `observe_cost`) defining shared interfaces and local cover patches |
| 3 | `invariant` | Design rule (`required` or `optional`, optional `when` guard); `required` invariants are enforced by `verify` and always preserved by `solve` |
| 4 | `operation` | State transition (`x.f' = expr;`, optional `when` guard); unguarded and finite-control transitions run in `verify --all-words`, while numeric-guarded transitions hand off to `tla export` |
| 5 | `change` | Permitted edit space (`fix` immutable slots/views, `allow x.f = expr [cost C]`, `observe_cost`, `goal` using `x.f'`, `invertible` ring-unit condition `D(g)`) |
| 6 | `correspondence` | Structural alignment across schemas, services, versions, or granularities (`map`, `lift`, `domain`, `preserve`, `translate`, `check_word`, `lift_word`, `symmetry`, `transition`, `allow_symmetry`) |
| 7 | `migration` | Staged rollout specification (`max_concurrent_changes`, `max_temporary_bridges`, `max_steps`, `bridge`, `phase`, `step`) |

```text
law BillingRules using Billing {
  expose pub_api(inv: Invoice) {
    reads inv.status, inv.total;
  }

  invariant required balance_eq(inv: Invoice) when inv.status == InvoiceStatus.Issued {
    inv.subtotal - inv.discount == inv.total
  }

  change adjust_discount(inv: Invoice, d: Z) {
    fix inv.subtotal;
    fix inv.status;
    allow inv.discount = d cost 1;
    allow inv.total = inv.subtotal - d cost 1;
  }
}
```

> **Guard discipline**: If a `when` guard evaluates to `false`, the subject is marked `not_applicable` (counted as neither established nor refuted). If the guard depends on `missing`, ArchSig never short-circuits to `established`—it returns `undetermined` with the guard's missing slots.

## 5. Observation DSL (`*.archmap`)

`.archmap` records four pure observation constructs—never conclusions or solver directives:

1. **`origin`**: Separates `Origin.mode` (`observed` | `proposed` | `specification`) from `Origin.kind` (`static_analysis` | `runtime_observation` | `llm_candidate` | `human_adopted`), with optional default `@ "rel/path:L1-L2"` and `note`.
2. **`snapshot` (and `extends`)**: Declares `subject`, `update`, `remove`, `complete E [where field == subj]` (required for open-domain `forall x: E` quantification), and disputed `candidate` assignments or `candidate alias u1 == b1`.
3. **`interpretation`**: Multiple candidate interpretations (`branch`) on a snapshot, with optional parameters and `where` constraints.
4. **`trace`**: Black-box operation I/O traces (`[step1, step2] => value;`) for minimal linear realization reconstruction (`plan-obs --from-trace`).

```text
archmap BillingObs using Billing {
  origin sa_core observed via static_analysis @ "src/invoice.rs:10-28";

  snapshot v1 by sa_core {
    subject inv1: Invoice @ "src/invoice.rs:12-20" {
      status   = InvoiceStatus.Issued;
      subtotal = 1000;
      discount = 200;
      total    = 800;
    }
    complete Invoice by sa_core @ "src/invoice.rs:10-28";
  }
}
```

## 6. Unified Response Envelope (`archsig.response/1`)

Every command emits one deterministic canonical JSON line on `stdout` (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`). Use `--format pretty` for indented JSON or `-H` / `--human` for human-readable output.

```json
{
  "format": "archsig.response/1",
  "semantics": "archsig/0.6.0",
  "command": "solve",
  "verdict": "refuted",
  "exit_code": 1,
  "interrupt_kind": null,
  "handle": "h_sol_9f2a4c",
  "summary": "No integer repair exists under adjust_discount (solvable over Q, obstructed mod 4)",
  "findings": [
    {
      "id": "f_01",
      "kind": "obstruction",
      "severity": "blocking",
      "code": "integer_prime_power_unsolvable",
      "title": "Integer repair obstruction (locally unsolvable mod 4)",
      "detail": { "modulo": "4", "rational_solution": "-1/2", "snf_agrees": true },
      "locations": [
        {
          "path": "services/ledger/balance.rs",
          "line_start": 42,
          "line_end": 58,
          "origin_id": "sa_ledger",
          "origin_mode": "observed",
          "origin_kind": "static_analysis"
        }
      ]
    }
  ],
  "candidates": [],
  "missing_slots": [],
  "next_actions": [
    {
      "action": "ask_human",
      "gate": "review_constraints_or_scope",
      "reason": "Review integer constraint or expand change scope"
    }
  ],
  "proof_scope": {
    "scope_kind": "exact_algebraic_model",
    "backends_used": ["snf", "integer_obstruction"],
    "source_freshness": "fresh",
    "applicability_satisfied": true,
    "bounded": false,
    "vacuously_true_empty_fiber": false,
    "reevaluation_verified": true,
    "caveat": "Exact verification on the mathematical model; confirm with archsig diff and tests after code edits."
  },
  "evidence_ref": ".archsig/evidence/h_sol_9f2a4c.json",
  "issues": []
}
```

Key envelope fields:
- **`verdict`** (8 variants): `established`, `refuted`, `undetermined`, `usage`, `invalid`, `unsupported`, `error`, `interrupted`.
- **`handle` & `evidence_ref`**: Deterministic handle (`h_<cmd3>_<hex>`) persisted under `.archsig/store/<handle>.json` and `.archsig/evidence/<handle>.json` for compute commands (`null` for maintenance/info commands and pre-compute failures; `show` and `explain` retain the referenced handle's metadata).
- **`findings[]`**: 11 typed kinds (`violation`, `counterexample`, `obstruction`, `conflict`, `missing`, `candidate_solution`, `migration_step`, `visibility_gap`, `regression`, `realization`, `undetermined_reason`), strict `Object` `detail` validated fail-closed per `code`, and 1-based `locations[]` with origin metadata.
- **`candidates[]`**: Indexed candidate solutions selectable via `<handle>#<index>`.
- **`missing_slots[]` & `next_actions[]`**: Exact unobserved slots and machine-actionable next steps (`run_command`, `record_observation`, `run_tla`, `adjust_limit`, `ask_human`).
- **`proof_scope`**: Reports `scope_kind` (`exact_algebraic_model` | `bounded_model_check` | `partial_evaluation`), `backends_used`, `source_freshness` (`fresh` | `stale` | `unchecked`), `applicability_satisfied`, `bounded`, `vacuously_true_empty_fiber`, `reevaluation_verified`, and `caveat`.

## 7. All 10 Exit Codes

| Exit | Verdict | Meaning |
| ---: | --- | --- |
| `0` | `established` | Rules hold, solution found, or maintenance/info command succeeded |
| `1` | `refuted` | Rule violation, conflict, unsolvable obstruction, freshness drift, or `fmt --check` diff |
| `2` | `undetermined` | Unobserved dependency, empty fiber, out-of-scope boundary, or resource limit exceeded |
| `64` | `usage` | Bad CLI arguments/flags (`conflicting_flags`) or ambiguous snapshot DAG |
| `65` | `invalid` | DSL syntax/type/reference/conclusion-injection error, stale handle, or `--locked` drift |
| `69` | `unsupported` | Unsupported external feature (e.g., non-scalar TLA+ export type) |
| `70` | `error` | I/O failure, write lock contention, or internal error |
| `124` | `interrupted` | `--timeout` exceeded (`interrupt_kind: "timeout"`) |
| `130` | `interrupted` | Interrupted via `SIGINT` (`interrupt_kind: "SIGINT"`) |
| `143` | `interrupted` | Interrupted via `SIGTERM` (`interrupt_kind: "SIGTERM"`) |

## 8. Human Output (`-H`) & Audit Evidence (`evidence.json`)

Passing `-H` / `--human` renders any `archsig.response/1` through the shared human formatter (verdict banner, summary, line-annotated findings, next actions, proof scope, and evidence pointer). Running `archsig explain <handle> -H` renders four structured offline audit sections: **Observed Facts & Sources**, **Applicability Checks**, **Backends & Evidence Summary**, and **Re-evaluation & Verification**.

Full algebraic certificates, minimal conflict sets (MUS), and independent model re-evaluation logs are stored in `.archsig/evidence/<handle>.json` and can be inspected via `archsig show <handle> --evidence` or expanded inline with `--full-evidence`.
