---
layout: archsig.njk
lang: en
navSection: docs
docsLayout: true
title: "Unified DSL & I/O — ArchSig v0.6.1"
heading: "Unified DSL & I/O Specification"
eyebrow: "DOCS // UNIFIED DSL"
description: "Complete syntax and contract for ArchSig v0.6.1 (v0.6.x series, semantics archsig/0.6.0): archsig.workspace, .atoms, .law (all 7 primitives), .archmap, archsig.lock, archsig.response/1, and all 10 exit codes."
order: 212
llmsLabel: "ArchSig Docs: Unified DSL & I/O (EN)"
---

> **What you will learn**: This page covers the exact syntax for ArchSig's 5 input files—including all 7 Law primitives and exact numeric types—and the output contract shared by all 16 commands. Use it as your reference for `archsig.response/1`, exit codes, and human-readable vs. audit output.

ArchSig v0.6.1 uses one **Unified DSL** for all input files and one deterministic JSON response envelope (**`archsig.response/1`**, protocol `semantics: "archsig/0.6.0"`, preserved across the `v0.6.x` series) across all 16 commands.

## 1. The 5 Input File Roles

| File | What Goes In It | Maintained By |
| --- | --- | --- |
| `archsig.workspace` | Repository `root`, explicit `schemas` / `laws` / `maps` lists, optional `default_snapshot`, `limit KEY = N;` overrides | Human / AI (`archsig init`) |
| `*.atoms` | `schema`: `entity`, `arrow`, `data`, `align` (non-empty description strings required on every item) | Human / AI |
| `*.law` | `law`: 7 orthogonal primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) | Human / AI |
| `*.archmap` | `origin`, `snapshot` (`subject` / `update` / `remove` / `complete` / `candidate`), `interpretation`, `trace` | External observers (static analyzers, runtime traces, AI via `archsig record`, humans) |
| `archsig.lock` | Canonical schema digests, file SHA-256 hashes, 0-based `byte_span start..end`, `excerpt_digest` | **CLI-managed only** |

All input files must be UTF-8 without BOM. Legacy JSON inputs are rejected with exit `65`. Line comments (`// ...`) are dropped during formatting, while doc comments (`/// ...`) directly above a declaration are preserved cleanly by `archsig fmt` and `archsig record`.

### Exact Numbers, Lexical Rules & Provenance Guards

- **Exact numeric types only**: Arbitrary-precision integers `Z`, exact fractions `Q` (`3/2`; integer literals adapt to `Q` where `Q` is expected), and prime finite fields `Fp(p)` (`2 mod 7`, where `p` must be prime).
- **Rejected literals (exit `65`)**: Floats (`1.5`, `1e-3`), `-0`, `-0/k`, `1/0`, leading zeros (`01`), and composite `mod` moduli (including large composite `Fp` DoS inputs).
- **Case conventions**: Types, modules, and constructors start with an uppercase letter (`UpperIdent`: `[A-Z]...`). Fields, variables, declarations, and snapshot/subject IDs start with a lowercase letter (`LowerIdent`: `[a-z]...`).
- **No pre-baked conclusions (exit `65`)**: Verdict or diagnostic names (`is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal`, `cohomology`, `syzygy`, etc.) are blocked in `.atoms` and `.archmap` (normal domain names like `is_valid` and `type_ok_violated` are allowed). Trying to modify a `fix`ed field inside `allow` is also rejected as `conclusion_injection`.
- **Same-snapshot duplication & cross-origin overwrite guard (exit `65`)**: Duplicate field assignments inside the same `subject`/`update` block (`duplicate_field_assignment`) and conflicting same-snapshot `llm_candidate` overwrites on `static_analysis` or `human_adopted` slots (`cross_origin_overwrite_blocked`) are rejected fail-closed. Record disagreements with `--candidate` (including finite enums and finite `Text` candidates), arbitrate via `triage` / `triage --compare`, and promote confirmed choices via `record --adopt`.

## 2. Workspace File (`archsig.workspace`)

```text
workspace DeployGuard {
  root ".";
  schemas ["schemas/deploy.atoms"];
  laws    ["laws/deploy.law"];
  maps    ["maps/deploy.archmap"];
  default_snapshot v2;
  limit max_buchberger_pairs = 4096;
  limit max_safe_scheme_word_length = 16;
}
```

- `root` is the base directory for every `@ "rel/path:L1-L2"` anchor (1-based inclusive line range; absolute paths and `..` are rejected).
- If `default_snapshot` is omitted, ArchSig picks the single latest tip in the `extends` DAG—or exits `64` (`ambiguous_default_snapshot`) when multiple tips exist.

## 3. Schema File (`*.atoms`)

Schemas define code-independent types, with a required plain-text description on every declaration:

- **Scalars**: `Unit`, `Bool`, `Text`, `Z`, `Q`, `Fp(p)`
- **Algebraic data types**: `data` enums and tagged variants (positive self-recursion only)
- **Containers**: `Option<T>`, `List<T>`, `Set<T>`, `Map<K, V>` (finite or ref keys), tuples `(T1, T2)`
- **Relationships**: `Ref<E>`, `Owned<E, self>` / `Owned<E, parent>`, and directed `arrow` edges (with `from` / `to` endpoints)

```text
schema DeploySchema version 1 {
  data Env "Deployment environment" {
    Dev "Non-production development environment";
    Prod "Production environment";
  }

  data SameSite "Session cookie SameSite policy" {
    Strict "Strict same-site cookie isolation";
    Lax "Top-level navigation allowed";
    None "Cross-site cookie enabled";
  }

  entity ProdService "Cross-stack deployment boundary (K8s x TS x Terraform)" {
    env: Env "Target deployment environment";
    replicas: Z "Kubernetes Deployment replica count";
    pool_per_replica: Z "DB connections opened per app replica";
    db_max_conns: Z "Terraform RDS max_connections budget";
    tls_enforced: Bool "Whether TLS transport enforcement is enabled";
    cookie_samesite: SameSite "Session cookie SameSite attribute";
  }
}
```

## 4. Law File (`*.law`) — All 7 Primitives

Every rule, API boundary, state transition, repair space, alignment, and migration uses one of **7 orthogonal primitives**:

| # | Primitive | What It Expresses & Key Clauses |
| ---: | --- | --- |
| 1 | `view` | A pure helper or derived value (`match`, `forall`, `exists`, arithmetic, helper lookups), with optional `observe_cost` |
| 2 | `expose` | A public boundary (`reads`, `optional_reads ... cost`, `observe_cost`) defining shared interfaces and local cover patches |
| 3 | `invariant` | A rule that must hold (`required` or `optional`, optional `when` guard). `required` invariants gate `verify` and are preserved by `solve`; `optional` invariants surface as non-blocking `warning` findings via `verify --include-optional` |
| 4 | `operation` | A state transition (`x.f' = expr;`, optional `when` guard). Unguarded and finite-control transitions run in `verify --all-words`; numeric-guarded transitions hand off to `tla export` |
| 5 | `change` | An allowed repair space (`fix` untouched slots/views, `allow x.f = expr [cost C]`, `observe_cost`, `goal` using post-change `x.f'`, `invertible` ring-unit condition `D(g)`) |
| 6 | `correspondence` | How two schemas, services, versions, or granularities line up (`map`, `lift`, `domain`, `preserve`, `translate`, `check_word`, `lift_word`, `symmetry`, `transition`, `allow_symmetry`) |
| 7 | `migration` | A staged rollout plan (`max_concurrent_changes`, `max_temporary_bridges`, `max_steps`, `bridge`, `phase`, `step`) |

```text
law DeployRules using DeploySchema {
  expose pub_surface(s: ProdService) {
    reads s.env, s.replicas, s.tls_enforced, s.cookie_samesite;
  }

  invariant required pool_exhaustion_safe(s: ProdService) when s.env == Env.Prod {
    s.replicas >= 4 and s.replicas <= 10 and
    s.pool_per_replica >= 10 and s.pool_per_replica <= 20 and
    s.replicas * s.pool_per_replica <= s.db_max_conns
  }

  invariant required session_transport_hardened(s: ProdService) when s.env == Env.Prod {
    s.tls_enforced and s.cookie_samesite != SameSite.None
  }

  change harden_and_fit(s: ProdService, p: Z, ss: SameSite) {
    fix s.env;
    fix s.replicas;
    fix s.db_max_conns;
    fix s.tls_enforced;
    allow s.pool_per_replica = p cost 1;
    allow s.cookie_samesite = ss cost 1;
  }
}
```

> **How `when` guards behave**: If a `when` guard is `false`, that subject is marked `not_applicable` (counted as neither pass nor fail). If the guard depends on `missing`, ArchSig never short-circuits to `established`—it returns `undetermined` with the guard's missing slots.

## 5. Observation File (`*.archmap`)

`.archmap` stores pure observations recorded from outside ArchSig—never verdicts or solver hints—using four constructs:

1. **`origin`**: Pairs `Origin.mode` (`observed` | `proposed` | `specification`) with `Origin.kind` (`static_analysis` | `runtime_observation` | `llm_candidate` | `human_adopted`), plus an optional default `@ "rel/path:L1-L2"` anchor and `note`.
2. **`snapshot` (and `extends`)**: Records `subject`, `update`, `remove`, `complete E [where field == subj]` (needed to close open-domain `forall x: E` checks), and disputed `candidate` values (including finite enums and finite `Text` candidates) or `candidate alias u1 == b1`.
3. **`interpretation`**: Holds competing interpretations (`branch`) on a snapshot, with optional parameters and `where` constraints.
4. **`trace`**: Records black-box operation I/O logs (`[step1, step2] => value;`) for minimal linear model reconstruction (`plan-obs --from-trace`).

```text
archmap DeployObs using DeploySchema {
  origin sa_k8s observed via static_analysis @ "deploy/api.yaml:1-6";
  origin sa_app observed via static_analysis @ "src/db-pool.ts:1-5";
  origin sa_iac observed via static_analysis @ "infra/rds.tf:1-6";

  snapshot v2 by sa_k8s {
    subject api: ProdService @ "deploy/api.yaml:1-6" {
      env              = Env.Prod;
      replicas         = 8 @ "deploy/api.yaml:6-6";
      pool_per_replica = 15 by sa_app @ "src/db-pool.ts:2-2";
      db_max_conns     = 120 by sa_iac @ "infra/rds.tf:4-4";
      tls_enforced     = true by sa_app @ "src/db-pool.ts:3-3";
      cookie_samesite  = SameSite.Strict by sa_app @ "src/db-pool.ts:4-4";
    }
    complete ProdService by sa_k8s @ "deploy/api.yaml:1-6";
  }
}
```

## 6. Unified Response Envelope (`archsig.response/1`)

Every command writes one deterministic canonical JSON line to `stdout` (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`). Pass `--format pretty` for indented JSON or `-H` / `--human` for readable terminal output.

```json
{
  "format": "archsig.response/1",
  "semantics": "archsig/0.6.0",
  "command": "solve",
  "verdict": "refuted",
  "exit_code": 1,
  "interrupt_kind": null,
  "handle": "h_sol_9f2a4c",
  "summary": "No integer repair exists under rebalance_shards (solvable over Q, obstructed mod 4)",
  "findings": [
    {
      "id": "f_01",
      "kind": "obstruction",
      "severity": "blocking",
      "code": "integer_prime_power_unsolvable",
      "title": "Integer repair obstruction (locally unsolvable mod 4)",
      "detail": { "task_name": "rebalance_shards", "all_reeval_verified": true, "modulo": "4", "rational_solution": "-1/2", "snf_agrees": true },
      "locations": [
        {
          "path": "services/cluster/shards.rs",
          "line_start": 42,
          "line_end": 58,
          "origin_id": "sa_cluster",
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
      "options": ["relax_integer_constraint", "expand_allow_scope"],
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

Key fields at a glance:
- **`verdict`** (8 values): `established`, `refuted`, `undetermined`, `usage`, `invalid`, `unsupported`, `error`, `interrupted`.
- **`handle` & `evidence_ref`**: Compute commands save deterministic handles (`h_<cmd3>_<hex>`) under `.archsig/store/<handle>.json` and `.archsig/evidence/<handle>.json` (`null` for maintenance/info commands and pre-compute errors; `show` and `explain` keep the referenced handle's metadata).
- **`findings[]`**: Uses 11 typed `kind`s (`violation`, `counterexample`, `obstruction`, `conflict`, `missing`, `candidate_solution`, `migration_step`, `visibility_gap`, `regression`, `realization`, `undetermined_reason`), a fail-closed `Object` `detail` validated per `code`, and 1-based `locations[]` with origin metadata.
- **`candidates[]`**: Indexed repair/merge options you can reference later as `<handle>#<index>`.
- **`missing_slots[]` & `next_actions[]`**: Exact unread fields and structured next steps (`run_command`, `record_observation`, `run_tla`, `adjust_limit`, `ask_human`).
- **`proof_scope`**: States `scope_kind` (`exact_algebraic_model` | `bounded_model_check` | `partial_evaluation`), `backends_used`, `source_freshness` (`fresh` | `stale` | `unchecked`), `applicability_satisfied`, `bounded`, `vacuously_true_empty_fiber`, `reevaluation_verified`, and `caveat`.

## 7. All 10 Exit Codes

| Exit | Verdict | Meaning |
| ---: | --- | --- |
| `0` | `established` | Rules hold, solution found, or maintenance/info command succeeded |
| `1` | `refuted` | Rule violation, conflict, unsolvable obstruction, freshness drift, or `fmt --check` diff |
| `2` | `undetermined` | Missing observation, empty interpretation fiber, out-of-scope boundary, or limit exceeded |
| `64` | `usage` | Bad CLI arguments/flags (`conflicting_flags`) or ambiguous snapshot DAG |
| `65` | `invalid` | DSL syntax/type/reference/conclusion-injection error, stale handle, or `--locked` drift |
| `69` | `unsupported` | Unsupported external feature (such as a non-scalar type in TLA+ export) |
| `70` | `error` | I/O failure, write-lock contention, or internal error |
| `124` | `interrupted` | `--timeout` exceeded (`interrupt_kind: "timeout"`) |
| `130` | `interrupted` | Interrupted via `SIGINT` (`interrupt_kind: "SIGINT"`) |
| `143` | `interrupted` | Interrupted via `SIGTERM` (`interrupt_kind: "SIGTERM"`) |

## 8. Human Output (`-H`) & Audit Evidence (`evidence.json`)

Add `-H` / `--human` to any command to print a clean terminal report: verdict banner, summary, line-annotated findings, next actions, proof scope, and evidence path. Running `archsig explain <handle> -H` prints four offline audit sections: **Observed Facts & Sources**, **Applicability Checks**, **Backends & Evidence Summary**, and **Re-evaluation & Verification**.

Full algebraic certificates, minimal conflict sets (MUS), and independent model re-evaluation logs live in `.archsig/evidence/<handle>.json`. Inspect them anytime with `archsig show <handle> --evidence` or inline with `--full-evidence`.
