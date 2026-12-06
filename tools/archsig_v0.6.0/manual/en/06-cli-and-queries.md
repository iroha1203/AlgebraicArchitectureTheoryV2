# Chapter 6: CLI & Query Reference

This chapter summarizes all 11 ArchSig subcommands, common control flags, all 44 queries organized by user goal, and how to combine queries in a single `run`.

---

## 6.1 All 11 Subcommands

Every option accepts both `--flag value` and `--flag=value` (`inspect` is listed in two rows for its input-inspection and saved-result modes).

| Subcommand | Purpose | Syntax |
| --- | --- | --- |
| `digest` | Print vocabulary manifests and canonical SHA-256 digests | `archsig digest --atom-definition D ... [--project FILE]` |
| `check` | Statically validate Atom definitions, Law, and ArchMap (no query computation) | `archsig check --atom-definition D ... --law L [--archmap A] [--project FILE] [--out DIR]` |
| `inspect` (inputs) | List vocabularies, declarations, snapshots, subjects, and missing slots | `archsig inspect --atom-definition D ... [--law L] [--archmap A] [--project FILE]` |
| `inspect` (result) | Extract specific answers and evidence from a saved `result.json` (`archsig.result/4`) | `archsig inspect --result DIR [--answer ID ...] [--evidence]` |
| `run` | Execute queries in dependency order | `archsig run --atom-definition D ... --law L --archmap A (--ask 'ID=Q' ... \| --ask-file PATH) [--project FILE] [--out DIR] [--root REPO_DIR]` |
| `reobserve` | Re-verify and compare before (`--before-*`) and current inputs in one process | `archsig reobserve [--before-atom-definition D ...] [--before-law L] --before-archmap A (--before-ask 'ID=Q' \| --before-ask-file PATH) --atom-definition D ... --law L --archmap A (--ask 'ID=Q' \| --ask-file PATH) [--alignment JSON] [--out DIR]` |
| `evidence` | Verify file SHA-256, UTF-8 byte spans, and line ranges for selected atoms or the whole repository (`--root REPO_DIR --all`) | `archsig evidence --archmap A (--atom SNAP/ATOM ... \| --root REPO_DIR --all) [--source ID=FILE ...]` |
| `impact` | Compute the impact scope (`invalidation_cone`) from stale observations under `--root` | `archsig impact --atom-definition D ... --law L --archmap A --root REPO_DIR [--ask 'ID=Q' ... \| --ask-file PATH]` |
| `law-fibers` | Check whether equal observation values always yield equal rule verdicts on a finite evaluation table JSON | `archsig law-fibers --table TABLE.json` |
| `tla` | Export models to TLA+ (`tla export`) and ingest TLC logs/counterexamples into ArchMap (`tla ingest`) | `archsig tla export ... --reading R --out DIR` / `archsig tla ingest --mapping MAP.json --tlc-log TLC.log --archmap A --out OUT.json` |
| `version` | Print product version and supported `semantics` as JSON (`--version` equivalent) | `archsig version [--format json\|pretty\|human]` |
| `help` | Display usage and options (`--help` / `-h` equivalent) | `archsig help [COMMAND]` |

- In `reobserve`, omitting `--before-atom-definition` or `--before-law` inherits the current-side files.
- `--atom-definition`, `--ask`, `--ask-file`, `--shigure-limit`, `--answer`, `--atom`, `--source`, `--bound`, and `--param` are repeatable (duplicate keys are rejected).

---

## 6.2 Common & Control Options

| Flag | Commands | Behavior |
| --- | --- | --- |
| `--project FILE` | `check`, `run`, `digest`, `inspect`, `evidence`, `impact`, `tla export` | Load an explicit `archsig.project/1` manifest (CLI flags take precedence) |
| `--ask 'ID=QUESTION'` | `run`, `reobserve`, `impact` | Pass one query; always single-quote in POSIX shells to protect `$id` references |
| `--ask-file PATH` | `run`, `reobserve`, `impact` | Read one query per line (ignores blank lines and `#` comments; `-` reads from stdin) |
| `--root REPO_DIR` | `evidence`, `impact`, `run`, `tla ingest` | Base directory for local file freshness checks (`evidence`/`impact`), 1-based review line numbers (`run`), or relative `Location.path` resolution (`tla ingest`) |
| `--format json\|pretty\|human` | All except `help` | Output format (`json` default; `human` or `pretty` for interactive inspection) |
| `--detail concise\|full` | `run`, `reobserve` | Detail level for SHIGURE stdout (`concise` default; `--out` `result.json` always stores full data) |
| `--out PATH` | `check`, `run`, `reobserve`, `tla` | Destination directory or file (refuses to overwrite existing paths or symlinks by default) |
| `--create-parents` | `check`, `run`, `reobserve`, `tla` | Create missing parent directories for `--out` |
| `--overwrite` | `check`, `run`, `reobserve`, `tla` | Atomically replace an existing `--out` path after staging succeeds |
| `--no-fsync` | `check`, `run`, `reobserve`, `tla` | Skip `fsync` when writing `--out` (useful for temporary/test runs) |
| `--reuse OLD_DIR` | `run` | Re-validate a previous result against current inputs (SHIGURE queries are always recomputed) |
| `--jobs N` | All except `version`, `help` | Parallel worker count (default `1`); deterministic parallel execution matching `--jobs 1` byte-for-byte |
| `--timeout DURATION` | All except `version`, `help` | Cooperative wall-clock timeout (e.g. `500ms`, `30s`, `2m`, `1h`); exits `124` on timeout |
| `--shigure-limit KEY=N` | `run`, `reobserve` | Override any of the 50 SHIGURE resource limits with a positive integer (repeatable) |
| `--max-file-bytes N` | All except `version`, `help` | Maximum file read size in bytes (default `67108864` = 64 MiB) |
| `--verbose` / `--progress` | All except `version`, `help` | Print phase and per-query progress to stderr without polluting stdout JSON |

---

## 6.3 All 44 Queries Grouped by User Goal

In the syntax column, `B` denotes parameter bindings (`bind.p=@snap/subj`, or `p=@snap/subj` when not colliding with fixed argument names), and `?` marks optional arguments.

### Goal 1: Value Inspection & Rule Checking (6 queries)

| Query | Syntax | Description |
| --- | --- | --- |
| `evaluate` | `evaluate(Reading.view,on=Handle?,B)` | Evaluate a pure derived `view` on bound arguments |
| `check` | `check(Reading.law,on=Handle?,B)` | Check a `law` (unbound parameters are universally quantified across their type) |
| `build` | `build(Reading,on=@snap/root)` | Build the architecture `object` and operation `algebra` for a root |
| `map` | `map(N.Corr,on=@snap/c,reading=R,to_reading=R2?,kind=configuration\|object_algebra?)` | Verify whether a `correspondence` preserves configurations or operation algebra |
| `compose` | `compose($f.operation,then=$g.operation)` | Compose two operations, paths, or configuration maps |
| `compare` | `compare($a,to=$b,kind=value\|word\|action\|relation\|diagnostics,along=$op?)` | Compare values, operation words, actions, relations, or diagnostics between two results |

### Goal 2: Missing Information & Partial Evaluation (3 queries)

| Query | Syntax | Description |
| --- | --- | --- |
| `needed` | `needed($id)` | Return the unobserved slots blocking any `undetermined` query (including SHIGURE queries) |
| `observe` | `observe(View\|$obs.plan,on=$p.problem,within=Handle,output=decision\|assignment,B)` | Compute the minimal extra observations needed to decide repair feasibility or fix an assignment |
| `shigure_partial` | `shigure_partial(Target[, snapshot=Id][, bind...])` | Evaluate partially observed models with strong Kleene three-valued logic, supervaluation, or affine normalization, and extract Minimal Unsatisfiable Subsets (MUS) |

### Goal 3: Change Planning & Repair Exploration (12 queries)

| Query | Syntax | Description |
| --- | --- | --- |
| `prepare` | `prepare(Reading.law,using=Reading.chg,on=Handle,internal=Handle?,inputs=View?,B)` | Build a `RepairProblem` fixing target, allowed change, and unobserved inputs |
| `scopes` | `scopes($p.problem)` | Enumerate inclusion-minimal change scopes (`ranges`) sufficient to satisfy the rule |
| `solve` | `solve(Reading.law,using=Reading.chg,on=Handle,B)` / `solve($p.problem,within=Handle,mode=existence\|solutions?)` | Check solution existence or compute the full solution set within a change scope |
| `repair` | `repair(Reading.law,using=Reading.chg,on=Handle,B)` | Compute a unique repair assignment and repaired `object` |
| `candidate` | `candidate($s.solutions,index=0)` | Extract a concrete `assignment` from a solution set by 0-based index |
| `apply` | `apply($c.assignment,in=$s.solutions)` | Apply a chosen candidate assignment to produce a new `object` for downstream checks |
| `quotient` | `quotient(Reading.view,on=$s.domain\|$s.solutions,law=QName?,fiber.at=$y.value?,B)` | Check whether equal `view` values determine identical rule verdicts across candidates |
| `shigure_preservation` | `shigure_preservation(Target[, ...])` | Check whether a change preserves Laws and allowed operation words via polynomial residual ideals (supports auto-conversion) |
| `shigure_solve` | `shigure_solve(Target[, ...])` | Solve parametric repair spaces, restore updated operations/rules, and re-evaluate in the model—or return an `empty_witness` certificate (supports auto-conversion) |
| `shigure_interaction` | `shigure_interaction(Target[, ...])` | Identify interacting variables and minimal failing subfamilies behind a preservation failure (supports auto-conversion) |
| `shigure_repair_obs` | `shigure_repair_obs(Target[, ...])` | Compute optimal adaptive observation decision trees, three-term scope conservation identities, integer residue/free obstruction separations with refutation pairs, and Pareto-optimal fronts (including non-convex fronts) over overwrite scopes and observation costs |
| `shigure_safe_scheme` | `shigure_safe_scheme(Target[, ...])` | Derive the maximal all-word-invariant safe state scheme, stabilizing word length ($m_0$), closure identities, non-reduced and dual-number probe safety, and shortest counterexample operation words under unguarded global polynomial operations |

### Goal 4: Multi-Source Conflict Prioritization & Differential Reuse (3 queries)

| Query | Syntax | Description |
| --- | --- | --- |
| `shigure_multisource` | `shigure_multisource(Target[, ...])` | Enumerate higher-order conflicts across multiple sources, minimal support sets, minimum-cost combinations, and prioritized review items (`triage_items`) (supports auto-conversion) |
| `shigure_revision` | `shigure_revision(Target[, ...])` | Compute impact scopes (`invalidation_cone`), verify unaffected invariance, and reuse Smith normal form (SNF) decompositions when the operator is unchanged (supports auto-conversion) |
| `shigure_occurrence` | `shigure_occurrence(Target[, ...])` | Perform usage-context equivalence and alias analysis, computing sound quotients and minimum separating attribute counts |

### Goal 5: Team Assembly, Multi-PR Integration & Staged Migration (9 queries)

| Query | Syntax | Description |
| --- | --- | --- |
| `assemble` | `assemble(View,on=@snap/root,along=View,B,local.<p>=Handle...,design.<p>=Handle?)` | Assemble subsystem models and shared interfaces into a global `object` |
| `assemble_map` | `assemble_map(View,from=$a.assembly,to=$b.assembly,B)` | Assemble participant correspondences into a global `configuration_map` / `map` |
| `shigure_diagram` | `shigure_diagram(Target[, ...])` | Complete branching/parallel change diagrams (e.g. multi-PR merges), check commutativity residuals, and restore all vertices and edges |
| `shigure_path` | `shigure_path(Target[, ...])` | Find, concatenate, or subdivide staged migration paths across fixed or enlarged protocols and diagnose rejected steps |
| `shigure_transfer` | `shigure_transfer(Target[, ...])` | Verify valid-state transfer lifts, shared-word preservation, legacy-word lifting, and multi-step composition domains |
| `shigure_visibility` | `shigure_visibility(Target[, ...])` | Verify local visibility across allowed changes and detect false matches in shared checks, then enumerate inclusion-minimal and min-cost public interface completions |
| `shigure_migration_plan` | `shigure_migration_plan(Target[, ...])` | Optimize simultaneous change width and minimal bridge sets (`named_bridges`), state-graph shortest transitions with zero-cost cycles (`state_graph`), and tree-decomposition min-plus DP comparison groupoids (`tree_groupoid`) |
| `shigure_multi_lift` | `shigure_multi_lift(Target[, ...])` | Analyze 3+-way mixed and triple lift obstructions (including characteristics 2 and 3), finite automorphism overlap gluing corrections and abelian Čech coincidence, and future requirement lifts / smooth local charts / lost tangent directions |
| `shigure_open_repair` | `shigure_open_repair(Target[, ...])` | Construct external-independent impossibility certificates via dual functionals and ambient-allowed counterexamples from closed partial observations, verify boundary-pinned safe internal replacements (including finite-field multi-variable counterexamples), and check subdivision invariance and strict isomorphism |

### Goal 6: Advanced Algebraic & Geometric Analysis (11 queries)

These queries analyze multi-interpretation robustness and local-to-global obstructions using standard algebraic and geometric techniques:

| Query | Syntax | What it checks in software verification (mathematical method) |
| --- | --- | --- |
| `localize` | `localize($b.object,law=QName?,using=QName?,B)` | Construct a local observation system (`LocalSystem`) along declared `local` visibility |
| `diagnose` | `diagnose($l.system,degree=1?,side=equation\|semantic?)` | Detect whether locally consistent parts fail to glue globally (finite cohomology diagnostics) |
| `shigure_robustness` | `shigure_robustness(Target[, ...])` | Check whether a design candidate holds across all (or some) code interpretations consistent with current observations |
| `shigure_chevalley` | `shigure_chevalley(Target[, ...])` | Partition parameter space into four regions (all-pass, all-fail, mixed, empty) and search for rational points or global sections (constructible image over algebraic closure) |
| `shigure_observations` | `shigure_observations(Target[, ...])` | Compute inclusion-minimal, minimum-cost observation sets needed to distinguish interpretations with conflicting verdicts |
| `shigure_lift` | `shigure_lift(Target[, ...])` | Test whether a first-order repair lifts cleanly to the next order and locate obstructing relations (syzygy square-zero lift complex) |
| `shigure_artin` | `shigure_artin(Target[, ...])` | Determine the first finite truncation order at which a discrepancy appears and compare coefficient-ring changes (Artin quotient tests) |
| `shigure_diagnostics` | `shigure_diagnostics(Target[, ...])` | Analyze diagnostic dimension strata, coefficient changes, and Mayer–Vietoris gluing across parameters (diagnostic complexes) |
| `shigure_atlas` | `shigure_atlas(Target[, ...])` | Verify whether repair structure is preserved under finite-graph model refinement (repair-fiber isomorphism and counterexamples) |
| `shigure_hankel_realization` | `shigure_hankel_realization(Target[, ...])` | Test reachability and observability (separating dual surjectivity and cokernel torsion over integer domains), reconstruct minimal linear realizations from bounded-length input/output tables, and compute bounded-length isomorphisms or shortest separating operation words between minimal realizations |
| `shigure_integer_obstruction` | `shigure_integer_obstruction(Target[, ...])` | Test integer repairability over finite prime-power moduli with CRT reconstruction cross-checked against SNF, verify comparison-map zero reflection via mapping cone kernels, and compute discrete Hodge–Laplacian spectral products, harmonic regulators, and dual-cycle period lower bounds |

---

## 6.4 Mixed Execution, Multi-Subject Binding & Upstream References

A single `archsig run` can mix any combination of queries. ArchSig automatically resolves `$id` dependencies in topological order and emits results in your requested order (cyclic dependencies exit with `64`):

```sh
"$cli" run --project "$work/project.json" \
  --ask 'base=evaluate(Ledger.balance,bind.s=@v/acc1)' \
  --ask 'rep=repair(Ledger.balanced,using=Ledger.adjust,on=@v/root)' \
  --ask 'sh=shigure_solve(Ledger.adjust,snapshot=v,bind.Account=@v/acc1,architecture=$rep,limit=$base.value)' \
  --ask 'need=needed($sh)' \
  --out "$work/mixed-run"
```

- **Always single-quote `--ask`**: Double quotes let POSIX shells expand `$rep` or `$sh` to empty strings. Use `'...'` or `--ask-file`.
- **Disambiguating multiple subjects**: When a snapshot contains multiple subjects of the same entity type, specify `snapshot=<Snap>,bind.<Entity>=@<Snap>/<Subject>` (`<Entity>` is the full `N.E` or short name `E`; ambiguous targets exit with `65`).
- **Passing upstream outputs**: Pass scalar values as `<Param>=$id[.field]` and computed architectures as `architecture=$id`.

---

Previous: [Chapter 5: Practical Use Cases](05-use-cases.md) | [Index](README.md) | Next: [Chapter 7: Troubleshooting, Boundaries & Glossary](07-troubleshooting.md)
