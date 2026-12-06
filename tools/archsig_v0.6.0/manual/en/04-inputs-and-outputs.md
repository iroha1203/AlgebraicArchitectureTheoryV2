# Chapter 4: Inputs, Outputs & How to Read Results

This chapter describes the structure of ArchSig's three core inputs (Atom definition, ArchMap, Law DSL), the project manifest, and how to interpret CLI outputs, saved artifacts, and exit codes.

---

## 4.1 Shared Conventions

- **Semantics version**: Every input declares `"archsig/0.6.0"` for `semantics`.
- **Strict JSON rules**: UTF-8 without BOM, no duplicate keys, no unknown fields, no `null` values, maximum nesting depth `256`, and default file read limit `64 MiB` (configurable via `--max-file-bytes`).
- **Identifiers**:
  - General `Id`: `[A-Za-z][A-Za-z0-9_.-]*`
  - Law `Name`: `[A-Za-z][A-Za-z0-9_]*`, dot-separated `QName`
  - `Digest`: `sha256:` followed by 64 lowercase hex digits

---

## 4.2 Input 1: Atom Definition (`archsig.atom-definition/1`)

An **Atom definition** declares the shared vocabulary, types, and meanings of facts that can be observed from code. It holds no observed values.

```json
{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "OperationModel",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "OperationModel.Branch",
          "meaning": "A static control-flow branch partitioned by input guard conditions.",
          "parameters": [],
          "fields": [
            { "name": "conditionHolds", "type": "Bool", "meaning": "Whether the input guard holds on this branch." },
            { "name": "updateReached", "type": "Bool", "meaning": "Whether control reaches the state update statement." },
            { "name": "returnsNormally", "type": "Bool", "meaning": "Whether this branch exits via a normal return." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}
```

### Declaration Kinds

| `kind` | Purpose |
| --- | --- |
| `entity` | An observable structural unit (module, control branch, state record, configuration). May have a single `owner` field referencing a root entity (one level deep). |
| `arrow` | A directed relation between two entities sharing the same `owner` (fields `from` and `to`). |
| `correspondence` | A total mapping between two structures (`from`, `to`, and `Map` fields), with optional cross-type field `alignments`. |
| `data` | An algebraic data type with named constructors (positive self-recursion only; finite ground values). |

### Types & JSON Value Encodings

| Atom definition `Type` | Law DSL type | ArchMap JSON value |
| --- | --- | --- |
| `"Unit"`, `"Bool"`, `"Text"` | `Unit`, `Bool`, `Text` | `[]`, `true`/`false`, `"text"` |
| `"Z"` (integer) | `Z` | `"-12"` (string; `"-0"` forbidden) |
| `"Q"` (rational) | `Q` | `["-2", "3"]` (reduced numerator/positive denominator string pair) |
| `["Fp", "p"]` (prime field) | `Fp(p)` | `"0"` .. `"p-1"` |
| `["Ref", "N.E"]` | `N.E` | `["snapshot_id", "subject_id"]` |
| `["Owned", "N.E", "owner"]` | `N.E[owner]` | Declaration metadata; values are `Ref`s belonging to the same `owner` |
| `["Tuple", T, U]` / `["List", T]` / `["Set", T]` | `(T, U)` / `List<T>` / `Set<T>` | JSON arrays (no duplicates in `Set`) |
| `["Option", T]` | `Option<T>` | `{"none": true}` or `{"some": value}` |
| `["Data", "N.D"]` | `N.D` | `{"tag": "Ctor", "args": [...]}` |
| `["Map", E, F]` | `Map<E, F>` | `[[keyRef, valRef], ...]` |
| `["Term", [T, ...], U]` | `Term<(T, ...) -> U>` | `{"params": ["x"], "body": "x + 1"}` (pure closed expression) |

### Pinning Schema Digests

After creating or revising an Atom definition, run `archsig digest` to obtain its canonical SHA-256 digest and set the same `version` and `digest` in both Law (`use vocabulary`) and ArchMap (`vocabularies`). Whenever any declaration, `meaning`, or dependency changes, bump `version` and recalculate the digest.

---

## 4.3 Input 2: ArchMap (`archsig.archmap/2`)

An **ArchMap** records raw observed facts (`atoms`) and unverified conflict candidates (`candidates`) together with source references and provenance metadata.

```json
{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "namespace": "WorkflowModel",
      "version": "1",
      "digest": "sha256:..."
    }
  ],
  "sources": [
    {
      "id": "src_main",
      "uri": "file://sample_source.txt",
      "revision": "rev-1",
      "digest": "sha256:..."
    }
  ],
  "origins": [
    {
      "id": "o_static",
      "mode": "observed",
      "kind": "static_analysis",
      "method": "cargo clippy / AST inspection",
      "locations": [
        { "source": "src_main", "path": "sample_source.txt", "span": [0, 42] }
      ]
    }
  ],
  "snapshots": [
    {
      "id": "v1",
      "origin": "o_static",
      "subjects": [
        { "id": "acc1", "type": "WorkflowModel.Ledger", "origin": "o_static" }
      ],
      "atoms": [
        {
          "id": "a_bal",
          "subject": "acc1",
          "field": "WorkflowModel.Ledger.balance",
          "value": ["10", "1"],
          "origin": "o_static"
        }
      ]
    }
  ]
}
```

### Five Essential ArchMap Rules

1. **UTF-8 byte spans and file digests**: `Source.digest` is the SHA-256 of the entire file's bytes. `Location.path` is a `/`-separated path relative to the source root. `span` is a half-open UTF-8 **byte** interval `[start, end)` (not line numbers).
2. **Fact category (`Origin.mode`) and acquisition method (`Origin.kind`)**:
   - `observed` origins require at least one `locations` entry pointing to implementation code. `proposed` and `specification` origins with empty `locations` require a non-empty `note`.
   - A snapshot and its `subjects`/`atoms` must share the same `Origin.mode`.
   - Any `Origin` referenced by SHIGURE queries **must** set `kind` (`static_analysis`, `runtime_observation`, `llm_candidate`, or `human_adopted`); omitting it fails validation with exit `65`.
3. **Strict separation of missing vs. zero/empty**: Leave unobserved fields out of `atoms`. Never substitute `0`, `false`, or `[]` for unknown values.
4. **Multi-source conflict candidates (`Snapshot.candidates`)**:
   - Confirmed `atoms[]` cannot contain duplicate `(subject, field)` entries.
   - When sources disagree, store competing values in `Snapshot.candidates[]` under distinct `origin` IDs. `candidates[]` may reference any registered origin (for example, a `proposed` + `llm_candidate` origin inside an `observed` snapshot).
   - If you compare confirmation costs, attach `cost` (non-negative integer or reduced positive-denominator rational string `"p/q"`) to **all** candidates or omit it from **all** candidates (partial costs fail validation).
5. **Delta snapshots (`base`)**: A snapshot can inherit from an existing `base` snapshot and apply only `put` (add/replace) and `remove` deltas to `subjects`, `atoms`, and `candidates`, preserving history cleanly across revisions.

---

## 4.4 Input 3: Law DSL (`archsig.law/2`)

A **Law** file references Atom definition vocabularies and declares views, mandatory/optional rules, local visibility, allowed changes, and SHIGURE declarations grouped into named **rule sets (`reading`)**.

```text
law "archsig.law/2" semantics "archsig/0.6.0";

reading Workflow {
  use vocabulary WorkflowModel version "1" digest "sha256:...";

  view total(s: Ledger): Q = s.balance + s.reserve;

  law required balanced(s: Ledger): s.balance + s.reserve = 0;
  law optional zeroPending(s: Ledger): s.pending = 0;

  local pub(s: Ledger) reads s.balance, s.reserve;

  change adjust(s: Ledger, d: Q) = s with {
    balance = s.balance + d,
    reserve = s.reserve - d
  };
}
```

### Key Constructs

| Keyword | Role |
| --- | --- |
| `reading <Name>` | A reusable rule set (namespace). Can import others via `use Other as O;` (no cycles). |
| `use vocabulary ...` | Pins an Atom definition namespace, version, and SHA-256 digest. |
| `view` | Pure typed readout derived from observed fields. |
| `law required` | Mandatory rule (specification, requirement, convention, or invariant). Supports an optional guard `when <cond>:` (defaults to `true`). |
| `law optional` | Advisory rule or unconfirmed hypothesis evaluated separately from mandatory rules. |
| `local ... reads ...` | Declares which fields are locally visible/exposed for local-to-global diagnostics. |
| `change` | Allowed modification operation. The first parameter is the target entity; remaining parameters are value types. `with` cannot mutate `owner`, references, `Map`, or subject rosters. |
| `relation` | Declares algebraic relations (such as commutativity) between operations or paths. |
| `shigure <kind> <Name>` | Specialized SHIGURE solver declarations (all 28 kinds: `presentation`, `comparison`, `change_spec`, `eval_condition`, `task`, `diagram`, `path`, `transfer`, `family`, `robustness`, `chevalley`, `observations`, `occurrence`, `partial`, `revision`, `multisource`, `visibility`, `lift`, `artin`, `diagnostics`, `atlas`, `repair_obs`, `migration_plan`, `safe_scheme`, `multi_lift`, `open_repair`, `hankel_realization`, `integer_obstruction`). Can coexist with ordinary declarations in the same `reading`. |

### Automatic Conversion from Standard Rule Sets to SHIGURE

For polynomial and affine rules, you do not need to write explicit `shigure ...` blocks to run these five SHIGURE queries directly on a standard `reading`:

- `shigure_preservation`, `shigure_solve`, `shigure_interaction` (target: `Reading.Change`, or `Reading` if it has a single `change`)
- `shigure_revision`, `shigure_multisource` (target: `Reading`)

If a standard rule set contains unsupported constructs for automatic conversion—such as guarded `change`/`law`, inequalities (`<`, `<=`, `>`, `>=`), `if`/`match`, quantifiers, non-scalar domains, or `rat(n, d)` outside domain `Q` / with non-literal arguments / `d <= 0`—ArchSig returns `undetermined` (`applicability_condition_not_met`) instead of approximating. (`rat(n, d)` with integer literals and `d > 0` in domain `Q` is supported across all five queries.)

---

## 4.5 Project Manifest (`archsig.project/1`) & `--ask-file`

When running repeated commands against the same project, define an explicit `archsig.project/1` manifest and pass `--project FILE` (ArchSig never searches for implicit config files). Explicit CLI flags override manifest values.

```json
{
  "format": "archsig.project/1",
  "semantics": "archsig/0.6.0",
  "atom_definitions": ["workflow.atoms.json"],
  "law": "workflow.law",
  "archmap": "workflow.archmap.json",
  "asks": [
    "tot=evaluate(Workflow.total,bind.s=@v1/acc1)",
    "bal=check(Workflow.balanced,bind.s=@v1/acc1)"
  ],
  "max_file_bytes": 67108864,
  "shigure_limits": {
    "max_buchberger_pairs": 4096
  }
}
```

- Relative paths inside a manifest resolve against the manifest file's directory.
- For larger query batches, put one `ID=QUESTION` per line in a file (blank lines and `#` comments are ignored) and pass `--ask-file PATH` (or `--ask-file -` for stdin).

---

## 4.6 Reading Outputs & Exit Codes

### stdout vs. stderr

- **stdout**: Normal results, mathematical refutations (`refuted`), and undetermined verdicts (`undetermined`) in JSON (default) or formatted output.
- **stderr**: Execution failure receipts (`archsig.receipt/1`) for invalid inputs, I/O errors, or timeouts, plus `--verbose`/`--progress` logs.
- Type, reference, and semantic validation (as well as multi-definition / multi-query batch checks) collects up to 50 errors in one pass, while JSON/Law syntax parse errors stop at the first error; partial `--out` artifacts are never created on failure.

### Output Format & Detail Level

| Option | Values | When to use |
| --- | --- | --- |
| `--format` | `json` (default) / `pretty` / `human` | Use `json` for automation; use `human` (with source snippets, carets, and hints) or `pretty` for interactive review. |
| `--detail` | `concise` (default for SHIGURE stdout) / `full` | `concise` summarizes verdicts and representative counterexamples, listing omitted keys in `omitted_fields`. Use `--detail full` for full stdout proofs, or `--out DIR` (which always saves full results). |

### Saved Output Directory (`--out DIR`)

For `check` and `run`, `--out DIR` writes the full result and input copies (refuses to overwrite existing paths unless `--overwrite` is passed):

```text
DIR/
├── result.json               # Full typed result (archsig.result/4)
└── inputs/
    ├── definitions/0.json    # Numbered copies of Atom definitions
    ├── law.law               # Copy of Law file
    └── archmap.json          # Copy of ArchMap file
```

Use `archsig inspect --result DIR [--answer ID] [--evidence]` to query saved `result.json` directories. (For `reobserve`, which writes `archsig.reobservation/1`, read `DIR/result.json` directly.)

### Exit Codes

| Exit code | `status` | Meaning |
| --- | --- | --- |
| `0` | `complete` | Command succeeded; all queries determined with no refutations; `evidence` all fresh; `law-fibers` adequate |
| `1` | `complete` | All queries determined with one or more `refuted`; `evidence --all` found stale/missing files; `law-fibers` found counterexamples |
| `2` | `partial` | One or more `undetermined` answers (determined refutations/establishments are preserved in the same output) |
| `64` | `invalid` | CLI usage error, unknown flag, invalid query syntax, query dependency `cycle`, or refusing to overwrite existing `--out` |
| `65` | `invalid` | JSON/Law syntax, type, reference, or digest error; duplicate fact; missing `Origin.kind`; conclusion injection; invalid TLC log |
| `69` | `unsupported` | Unsupported `format`/`semantics`, or unsupported types/constructs in `tla export` |
| `70` | `error` | Internal error or self-check inconsistency |
| `74` | `error` | File read/write/rename I/O error or `--max-file-bytes` exceeded |
| `124` | `interrupted` | `--timeout` exceeded (`details.reason: "timeout"`) |
| `130` / `143` | `interrupted` | Cooperative interruption via `SIGINT` / `SIGTERM` (already-computed answers are kept) |
| `141` | `error` | `BrokenPipe` on stdout/stderr |

### Three Things to Always Check

1. **Never judge by exit code alone**: Inspect each answer's `status`, `reasons`, and `counterexamples`.
2. **Watch for `applicability: "not_applicable"`**: When a `when` guard evaluates to `false`, exit code `0` still means the rule was skipped as not applicable—not that the rule body was proved.
3. **Check stderr on save failures (exit `74`)**: If `run` finishes computing but fails to write `--out`, stdout still contains the summary while stderr reports an exit-`74` receipt. Always check both exit code and stderr in scripts.

---

Previous: [Chapter 3: Using the Bundled SKILL (`archsig-observe`)](03-bundled-skill.md) | [Index](README.md) | Next: [Chapter 5: Practical Use Cases](05-use-cases.md)
