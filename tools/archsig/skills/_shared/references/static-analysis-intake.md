# Static Analysis Intake and Conflict Triage

See [Core Rules](core-rules.md) for the canonical `Origin.mode`/`via` matrix and conclusion-injection ban. This reference gives concrete multi-language extraction recipes for `via static_analysis` and multi-source conflict resolution via `triage`.

## 1. Mechanical Certainty Boundary (`static_analysis` vs `llm_candidate`)

Use `--via static_analysis` **only** when a fact comes directly from executing and parsing a deterministic compiler, type checker, AST parser, schema parser, or structural linter with exact 1-based line ranges:

- **`via static_analysis` (allowed)**: compiler JSON diagnostics (`clippy --message-format=json`), package/module graph JSON (`cargo metadata`, `go list -json`, `depcruise`), AST dumps (`python3 -m ast`, TS Compiler API), type-checker JSON (`pyright --outputjson`), parsed linter JSON (`eslint --format json`).
- **`via llm_candidate` (mandatory otherwise)**: `rg`/`grep` text matches, regex heuristics, indirect wrapper inference, or direct human/agent source inspection without running a static analyzer. Conflicting or unverified readings go into `candidate` (`--candidate --mode proposed`).
- **`specification via human_adopted`**: rules or bounds extracted from API/DB specs (OpenAPI, SQL DDL) once adopted for comparison against implementation facts.

## 2. Concrete Language & Spec Extraction Recipes

All examples emit `.archmap` facts or JSONL lines consumable directly by `archsig record --batch -`.

### 2.1 Rust (`cargo metadata` + `cargo clippy` + `rust-analyzer` / AST)

Extract crate dependency edges and compiler-verified items into `observed via static_analysis`:

```sh
# Extract local workspace crate edges into record --batch JSONL (POSIX sh/awk/jq-free or python/jq helper)
cargo metadata --no-deps --format-version 1 > "$work/rust-meta.json"
cargo clippy --message-format=json > "$work/rust-clippy.jsonl" || true
```

Map crate `manifest_path:L1-L2` or span lines (`spans[0].line_start..line_end` in `clippy` JSON) directly to `@ "src/lib.rs:10-24"`. Example batch JSONL line (consumed by `archsig record --batch - --map maps/arch.archmap --snapshot v1`):

```json
{"origin":"sa_rust","mode":"observed","via":"static_analysis","at":"crates/api/src/routes.rs:14-42","snapshot":"v1","subject":"api_mod:Module","owned_by":"sys_main","set":{"layer":"Layer.Api","limit":2}}
```

For `Text` fields in `record --batch` JSON `set` maps, wrap the value as a DSL string literal (`"\"pkg\""`, e.g. `json.dumps(text_val)`); unquoted JSON strings are parsed as DSL expressions (identifiers, `@snap/subj`, or enum variants like `"Layer.Api"`).

### 2.2 TypeScript / JavaScript (`tsc` / `depcruise` / `eslint --format json`)

Extract module import graphs and rule violations with exact AST spans:

```sh
npx depcruise --output-type json src > "$work/ts-deps.json"
npx eslint --format json src > "$work/eslint.json" || true
```

Map each `modules[].source` and `dependencies[].resolved` edge to `Dependency` (`from`/`to`) anchored at the import line range (`1-based`). Keep `via static_analysis` strictly limited to parsed dependency edges/type fields; put inferred handler side effects in `--via llm_candidate`.

### 2.3 Python (`python3 -m ast` / `pyright --outputjson`)

Use Python's built-in AST (`lineno` / `end_lineno`) and static type checker rather than regex matching:

```sh
pyright --outputjson > "$work/pyright.json" || true
python3 - <<'PY' > "$work/py-facts.jsonl"
import ast, json, pathlib
for p in sorted(pathlib.Path("src").rglob("*.py")):
    tree = ast.parse(p.read_text(), filename=str(p))
    for node in tree.body:
        if isinstance(node, ast.ImportFrom) and node.module:
            rec = {
                "origin": "sa_py", "mode": "observed", "via": "static_analysis",
                "at": f"{p}:{node.lineno}-{node.end_lineno or node.lineno}",
                "snapshot": "v1",
                "subject": f"imp_{p.stem}_{node.lineno}:ImportEdge",
                "set": {"src_mod": json.dumps(p.stem), "dst_mod": json.dumps(node.module)}
            }
            print(json.dumps(rec))
PY
```

*(Run this only during extraction inside your target repo workflow; verification scripts bundled with ArchSig use zero Python.)*

### 2.4 Go (`go list -json` / `go vet -json`)

```sh
go list -json ./... > "$work/go-pkgs.json"
go vet -json ./... 2> "$work/go-vet.jsonl" || true
```

Anchor each package's `Imports` against the package `GoFiles[0]:1-1` (or AST import line), and verify forbidden package imports in `.law` (`no_upward_dep`).

### 2.5 OpenAPI / SQL DDL (Specification vs Implementation Reconciliation)

Parse deterministic schema constraints from OpenAPI YAML/JSON or SQL `CREATE TABLE` (`NOT NULL`, `CHECK`, `FOREIGN KEY`) as `specification via human_adopted` (after confirmation), and keep diverging runtime/code bounds in `candidate` (`proposed via llm_candidate`) so `archsig triage` highlights spec-vs-code mismatches cleanly:

```archsig
origin spec_ddl specification via human_adopted @ "db/schema.sql:12-18";
origin code_llm proposed via llm_candidate @ "src/pool_config.rs:40-48" note "unvalidated pool connection cap";
```

## 3. Conflict Triage and Resolution Workflow

When multiple origins disagree on the same slot (including finite `Text` candidates), record competing values via `--candidate`, prioritize confirmation with `triage`, or compare independent observer snapshots directly with `triage --compare`:

```sh
archsig record --workspace "$ws" --map maps/cfg.archmap --snapshot v1 \
  --candidate --origin code_llm --mode proposed --via llm_candidate \
  --at src/pool_config.rs:40-48 --note "wrapper pool cap mismatch" --set p1.max_conns=64

archsig triage --workspace "$ws" --snapshot v1 -H
# Or compare two or more independent observer snapshots directly:
archsig triage --workspace "$ws" --compare obs_a obs_b -H
```

- `verdict: "refuted"` (exit `1`): reports minimal conflict sets (MUS) / verdict-flipping slots, priority (`high_llm_candidate` -> `medium_conflict` -> `low_unverified`), 1-based `locations[]`, minimal confirmation supports (`candidates[]`), and HumanGate `confirm_observation`.
- After human inspection of the cited lines:
  - Promote the human-confirmed triage candidate directly as `observed via human_adopted`:
    ```sh
    archsig record --workspace "$ws" --map maps/cfg.archmap \
      --adopt <triage_handle>#<idx> --snapshot v2 --extends v1
    archsig diff v1 v2 --target PoolRules.pool_cap_ok
    ```
  - Or withdraw an incorrect candidate (`archsig record --map maps/cfg.archmap --snapshot v1 --remove candidate p1.max_conns`) and record the confirmed value in `v2 extends v1`.
