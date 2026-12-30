# Chapter 4: Inputs, Outputs & How to Read Results

[<- Chapter 3: Bundled SKILL](03-bundled-skill.md) | [Back to Contents](README.md) | [Next: Practical Use Cases ->](05-use-cases.md)

## 1. Five Unified DSL File Roles

| File | Contents | Author |
| --- | --- | --- |
| `archsig.workspace` | Repository `root`, explicit `schemas`/`laws`/`maps` lists, optional `default_snapshot`, `limit KEY = N;` overrides | Human / AI (`init`) |
| `*.atoms` | `schema`: `entity`, `arrow`, `data`, `align` (non-empty description strings required) | Human / AI |
| `*.law` | `law`: 7 primitives (`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`) | Human / AI |
| `*.archmap` | `origin`, `snapshot` (`subject`/`update`/`remove`/`complete`/`candidate`), `interpretation`, `trace` | AI (`record`) / Human |
| `archsig.lock` | Schema canonical digests, file SHA-256, 0-based `byte_span start..end`, `excerpt_digest` | **CLI-managed only** |

- **No JSON input & no manual digests**: JSON syntax inputs are rejected with exit `65`. 1-based source provenance anchors `@ "rel/path:L1-L2"` may be placed on `origin` declarations or directly on individual facts (`subject` / `update` / field assignments / `candidate` / `branch` / `trace`). Re-observing an anchor with explicit `--at` via `archsig record` atomically syncs that anchor in `archsig.lock` without masking unrelated drifted anchors.
- **Exact numeric domains**: Arbitrary-precision integers `Z`, exact rationals `Q` (`3/2`; integer literals adapt in `Q` context), and prime finite fields `Fp(p)` (`2 mod 7`). Floating-point literals (`1.5`), `-0`, `1/0`, and composite `mod` are rejected with exit `65`.
- **Conclusion-injection guard**: Identifiers such as `is_violation`, `has_mismatch`, `verdict`, `obstruction`, or `residual_ideal` in `.atoms`/`.archmap` (while domain identifiers like `is_valid` are permitted), or updating a `fix`ed field inside `allow`, trigger `conclusion_injection` (exit `65`).
- **Same-snapshot duplication & provenance guard**: Duplicate field assignments within the same `subject`/`update` block (`duplicate_field_assignment`) and conflicting same-snapshot `llm_candidate` overwrites on `static_analysis` or `human_adopted` slots (`cross_origin_overwrite_blocked`) are rejected automatically with exit `65`. Record conflicting claims with `--candidate` (including finite enums and finite `Text` candidates), arbitrate them with `archsig triage` (or `triage --compare` across observer snapshots), and promote human-confirmed choices via `record --adopt` into `observed via human_adopted`.

### Unified DSL Quick Reference

- **Schema types (`*.atoms`)**: Scalars (`Bool`, `Z`, `Q`, `Fp(p)`, `Text`), algebraic `data` enums/variants, containers (`Option<T>`, `Set<T>`, `Map<K, V>`, tuples), structural references (`Ref<E>`, `Owned<E, self>`), and directed edges (`arrow`).
- **Seven Law primitives (`*.law`)**:

| Primitive | Purpose |
| --- | --- |
| `view` | Pure derived expression (supports `match`, `forall`, `exists`, arithmetic, and helper lookups) |
| `expose` | Public boundary / observable interface fields shared across modules or replacements |
| `invariant` | Design rule (`required` or `optional`, with optional `when` guard) evaluated on observations (`optional` rules surface as non-blocking warnings via `verify --include-optional`) |
| `operation` | State transition (unguarded or `when`-guarded) used by `--all-words` and `tla export` |
| `change` | Permitted edit space (`fix` immutable slots, `allow ... [cost C]`, optional `goal` / `invertible`) |
| `correspondence` | Structural alignment across schemas, services, or before/after revisions |
| `migration` | Staged rollout specification (phases, step budgets, transition guards) |

- **Lock freshness states (`archsig.lock`)**:

| State | Meaning | Safe Recovery |
| --- | --- | --- |
| `fresh` | All locked schemas and excerpts match source files byte-for-byte | No action needed |
| `line_shifted` | Exact excerpt moved uniquely to another line range in the same file | Run `archsig lock --relocate` |
| `stale_content` | Source text at the anchored lines changed | Inspect lines -> record `v2 extends v1` with explicit `--at` if semantics changed (auto-syncs that anchor in `archsig.lock`), or `archsig lock --rehash --anchor "path:L1-L2"` only if unchanged |
| `missing_file` | Anchored source file no longer exists | Re-observe moved/deleted files into a new snapshot |

## 2. Unified Response Envelope (`archsig.response/1`)

All commands emit one deterministic JSON line on `stdout` (`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`):

- `verdict` (8 variants): `"established"`, `"refuted"`, `"undetermined"`, `"usage"`, `"invalid"`, `"unsupported"`, `"error"`, `"interrupted"`.
- `exit_code` & `interrupt_kind` (`null`, `"timeout"`, `"SIGINT"`, or `"SIGTERM"`).
- `handle` & `evidence_ref`: Populated for compute commands (`null` for `init`, `fmt`, `lock`, `record`, `status`, `version`, `help`, and pre-compute failures; `show` and `explain` retain the referenced handle's metadata without creating a new handle); references `.archsig/store/<handle>.json` and `.archsig/evidence/<handle>.json`.
- `findings[]`: Each finding carries `id`, `kind` (11 kinds), `severity`, `code`, `title`, `detail` (strict `Object` schema validated per finding code), and `locations[]` (1-based `line_start`/`line_end` + `origin_id`/`origin_mode`/`origin_kind`).
- `candidates[]`: Indexed candidate items selectable via `<handle>#<index>`.
- `missing_slots[]` & `next_actions[]`: Exact unobserved slots and typed next commands or human gates.
- `proof_scope`: `scope_kind` (`exact_algebraic_model` / `bounded_model_check` / `partial_evaluation`), `backends_used`, `source_freshness` (`fresh` / `stale` / `unchecked`), `applicability_satisfied`, `bounded`, `vacuously_true_empty_fiber`, `reevaluation_verified`, `caveat`.

## 3. All 10 Exit Codes

| Exit | Verdict | Meaning |
| ---: | --- | --- |
| `0` | `established` | Rules hold, solution found, or maintenance/info command succeeded |
| `1` | `refuted` | Rule violation, conflict, unsolvable obstruction, freshness drift, or `fmt --check` diff |
| `2` | `undetermined` | Unobserved dependency, empty fiber, out-of-scope boundary, or limit exceeded |
| `64` | `usage` | Bad CLI arguments/flags or ambiguous snapshot DAG |
| `65` | `invalid` | DSL syntax/type/reference/conclusion-injection error, stale handle, or `--locked` drift |
| `69` | `unsupported` | Unsupported external feature (e.g. non-scalar TLA+ export type) |
| `70` | `error` | I/O failure, write lock contention, or internal error |
| `124` | `interrupted` | `--timeout` exceeded (`interrupt_kind: "timeout"`) |
| `130` | `interrupted` | Interrupted via `SIGINT` |
| `143` | `interrupted` | Interrupted via `SIGTERM` |

## 4. Human Output (`-H` / `--human`) & Audit Evidence (`evidence.json`)

Pass `-H` / `--human` to render any `archsig.response/1` through the shared human-readable formatter (verdict header, summary, line-annotated findings, next actions, proof scope, and evidence handle pointer; `archsig explain <handle> -H` renders 4 structured sections: Observed Facts & Sources, Applicability Checks, Backends & Evidence Summary, and Re-evaluation & Verification). Use `archsig show <handle> --evidence` or `--full-evidence` to inspect full audit certificates (algebraic proofs, minimal conflict sets, and independent model re-evaluation logs).
