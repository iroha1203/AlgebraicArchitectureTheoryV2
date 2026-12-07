# Unified Inputs and DSL Reference

## Contents

1. [File Types and Three-Layer Separation](#1-file-types-and-three-layer-separation)
2. [Lexical Rules and Strict Type System](#2-lexical-rules-and-strict-type-system)
3. [Workspace (`archsig.workspace`) and `archsig.lock`](#3-workspace-archsigworkspace-and-archsiglock)
4. [Schema DSL (`*.atoms`)](#4-schema-dsl-atoms)
5. [Observation DSL (`*.archmap`) and Provenance Separation](#5-observation-dsl-archmap-and-provenance-separation)
6. [Unified Law DSL (`*.law`): The 7 Primitives](#6-unified-law-dsl-law-the-7-primitives)
7. [No Conclusion Injection, `archsig fmt`, and Negative Rules](#7-no-conclusion-injection-archsig-fmt-and-negative-rules)

---

## 1. File Types and Three-Layer Separation

ArchSig v0.6.0 rejects JSON inputs completely and uses a single Unified DSL with shared lexical and type rules.

| File | Role | Author | Never Include |
| --- | --- | --- | --- |
| `archsig.workspace` | Root, input paths, default snapshot, default limits | Human / AI (`init`) | Observed values, SHA-256, conclusions |
| `*.atoms` | Shared vocabulary, types, doc strings, ownership, alignments | Human / AI | Observed values, verdicts, digests |
| `*.law` | The 7 primitives (rules, boundaries, ops, changes, links, migrations) | Human / AI | Snapshot measurements, conclusions, raw matrices |
| `*.archmap` | Provenance-backed facts, `candidate`, `interpretation`, `trace` | AI (`record`) / Human | Confirmation costs, conclusion flags, SHA-256, byte offsets |
| `archsig.lock` | Canonical vocabulary digest, file SHA-256, resolved `byte_span` | **CLI-managed only** | Manual edits |

---

## 2. Lexical Rules and Strict Type System

- **UTF-8 (no BOM)**: Invisible/bidirectional/zero-width Unicode characters are forbidden. Only `//` line comments and `///` doc comments are allowed.
- **Case-separated identifiers**:
  - `UpperIdent` (`[A-Z][A-Za-z0-9_]*`): `schema`, `law`, `archmap`, `workspace`, `entity`, `arrow`, `data`, constructor names.
  - `LowerIdent` (`[a-z][A-Za-z0-9_]*`): fields, variables, declarations, `snapshot`, `subject`, `origin`, `interpretation`, `branch`, `trace`.
- **Exact numeric literals (no floating-point)**:
  - `Z`: arbitrary-precision integers (`0`, `-42`); `-0` is rejected (exit `65`).
  - `Q`: exact rationals (`3/2`, `-5/4`); integer literals coerce to `n/1 : Q` where `Q` is expected. Floats like `1.5`, `1/0`, and general variable division `/` are rejected (exit `65`).
  - `Fp(p)`: prime field with prime `p >= 2` (`2 mod 7`); composite moduli like `2 mod 4` are rejected (exit `65`).
  - Implicit promotion between `Z`, `Q`, and `Fp(p)` expressions is forbidden.
- **Composite types**: `Unit`, `Bool`, `Text`, `Ref<E>`, `Owned<E, owner>`, tuples `(T0, T1)`, `List<T>`, `Set<T>`, `Option<T>`, `Map<K, V>`, `Fn<(Args) -> Ret>`.

---

## 3. Workspace (`archsig.workspace`) and `archsig.lock`

```archsig
workspace BillingAudit {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws ["laws/billing.law"];
  maps ["maps/billing.archmap"];
  default_snapshot v2;
  limit max_buchberger_pairs = 4096;
}
```

- When `--snapshot` is omitted, ArchSig uses `default_snapshot`, or the unique maximal snapshot in the `extends` DAG (multiple maximal snapshots fail with `ambiguous_default_snapshot`, exit `64`).
- `.archmap` stores only 1-based line anchors `@ "rel/path:L1-L2"`; `archsig lock` and `archsig record` manage `byte_span start..end`, `excerpt_digest`, and vocabulary digests in `archsig.lock`.

---

## 4. Schema DSL (`*.atoms`)

```archsig
schema Billing version 1 {
  entity Invoice "invoice record" {
    status: InvoiceStatus "lifecycle status";
    subtotal: Q "gross amount";
    discount: Q "applied discount";
    discount_cap: Q "max discount cap";
    total: Q "net invoice total";
  }

  data InvoiceStatus "invoice status" {
    Draft "draft";
    Confirmed "confirmed";
    Cancelled "cancelled";
  }
}
```

- Every `entity` field, `data` constructor, and `align` declaration requires a non-empty description string.
- Express single-level ownership with `entity Child owned by parent: Root` and `Owned<Child, self|parent>`, and transition edges with `arrow E owned by parent: Root { from: ...; to: ...; }`.

---

## 5. Observation DSL (`*.archmap`) and Provenance Separation

```archsig
archmap BillingObs using Billing {
  origin o_sa observed via static_analysis @ "src/invoice.rs:1-3";
  origin o_llm proposed via llm_candidate @ "src/wrapper.rs:5-8" note "hypothesis";

  snapshot v1 by o_sa {
    subject inv1: Invoice {
      status = InvoiceStatus.Confirmed;
      subtotal = 1000;
      total = 800;
    }
    candidate inv1.discount = 200 by o_sa;
    candidate inv1.discount = 300 by o_llm;
  }

  snapshot v2 extends v1 by o_sa {
    update inv1 {
      discount = 200;
    }
  }
}
```

- **Fact `mode` and inheritance rules**:
  - `observed`: requires a real-code `@ "rel/path..."` anchor on the `origin` or on each referencing fact (`subject`, `update`, field assignment, `candidate`, `branch`, `trace`). Fact anchors override container/origin anchors (`fact > container > origin`). An `observed` snapshot may only `extends` another `observed` snapshot; mixing `proposed` values is rejected (exit `65`).
  - `proposed`: for unverified hypotheses or TLA+ ingestion; may `extends` an `observed` snapshot to express deltas.
  - `specification`: fixed requirement statements from specifications.
- **Acquisition method (`via`)**: `static_analysis` (only from an actual tool run), `runtime_observation`, `llm_candidate` (always use this for direct agent reading), `human_adopted` (only after human confirmation).
- **Missing vs. absent vs. zero**: omitted or `missing` means unobserved (`missing_slots`); `none` is an empty `Option`; `0`, `false`, `[]`, `{}` are observed concrete values.
- **Candidate resolution under `extends`**: setting a concrete value in `v2 extends v1` via `update` automatically resolves inherited `candidate`s on that field. To withdraw a candidate without setting a value, use `remove candidate inv1.discount;`.
- **Advanced observation constructs**: alias candidate `candidate alias s1 == s2 by o;`, multi-interpretation branches `interpretation id on snap { branch b1(p: Q) where ... by o { ... } }`, operation I/O trace `trace id on Entity observing Type by o { [] => ...; [op(1)] => ...; }`.

---

## 6. Unified Law DSL (`*.law`): The 7 Primitives

Every Law declaration uses one of 7 orthogonal primitives:

| Primitive | Syntax Summary | Purpose |
| --- | --- | --- |
| `view` | `view f(x: E): T observe_cost C = expr;` | Pure derived quantity (including integer remainder `rem(e, m)`) |
| `expose` | `expose name(x: E) { reads ...; optional_reads ... cost C; observe_cost ... = C; }` | Local public boundary, optional reads, observation costs, closed-cover patches |
| `invariant` | `invariant required\|optional r(x: E, ...) when g { pred }` | Preservation constraints, applicability guard `when`, future-requirement parameters |
| `operation` | `operation op(x: E, ...) [when g] { x.f' = expr; }` | Unguarded total polynomial operations (`--all-words`) or guarded transitions (`tla export`) |
| `change` | `change ch(x: E, d: T) [cost C] { fix ...; allow x.f = expr [cost C]; observe_cost ...; goal ...; invertible ...; }` | Permitted repair/change space and target goals |
| `correspondence` | `correspondence c(a: E1 -> b: E2) { map ... -> ...; lift ...; domain ...; preserve ...; translate ...; check_word ...; lift_word ... max_length N; symmetry ...; }` | Cross-service, cross-language, cross-version, or cross-resolution mappings, symmetry, word translation |
| `migration` | `migration m(x: E) { max_concurrent_changes N; max_temporary_bridges N; max_steps N; bridge ...; phase ...; step ... from p1 to p2 via ... changes [...] cost C width W after ...; }` | Staged migration state graph, temporary bridges, concurrency width, treewidth-optimal planning |

- Use `==` for equality comparison and `=` for assignment/definition.
- All `required invariant`s are enforced during `change` regardless of `fix` clauses.
- Inside `goal` and `invertible`, `x.f'` refers to the post-change value and `x.f` to the pre-change value.

---

## 7. No Conclusion Injection, `archsig fmt`, and Negative Rules

- **Contextual field keywords**: Structural/command words (`version`, `count`, `cost`, `domain`, `origin`, `phase`, `step`, `limit`, `data`, `map`, `view`, etc.) are valid as field names in `.atoms`, field accesses/assignments, `allow`/`fix`/`lift`, and `.archmap` facts; core expression/literal keywords (`true`, `false`, `and`, `or`, `not`, `if`, `let`, etc.) stay reserved, and `from`/`to` remain exclusive to `arrow` endpoints.
- **No conclusion injection**: `.atoms` and `.archmap` (including `archmap` module names and `origin` IDs, while excluding `.law` declarations) reject exact blacklisted terms (`residual_ideal`, `empty_witness`, `obstruction`, `syzygy`, `cohomology`, `cech_defect`, `invalidation_cone`, `minimal_conflict_sets`, `minimal_supports`, `law_holds`, `verdict`, `proof_scope`), standalone conclusion tokens (`verdict`, `established`, `refuted`, `undetermined`, `obstruction`, `cohomology`, `syzygy`, `violation`, `repairable`, `unrepairable`), and `is_`/`has_` + `mismatch`/`violated` (`conclusion_injection`, exit `65`). Business state identifiers such as `is_valid`, `has_valid_license`, `has_valid_token`, `has_validation`, `is_validator`, and `type_ok_violated` are allowed. Allowing a `fix`ed field in `allow` is also rejected.
- **`archsig fmt`**: enforces 2-space indentation, no trailing whitespace, LF newlines, reduced rationals, and normalized `Fp(p)` (`0..p-1`). Use `fmt --check` in CI.
