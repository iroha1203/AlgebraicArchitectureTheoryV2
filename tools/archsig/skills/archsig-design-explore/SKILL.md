---
name: archsig-design-explore
description: Explore repair candidates, design alternatives, structural reuse (`solve --from`), Pareto-optimal change scopes, future-requirement resilience, internal implementation replacements, and staged migration plans using ArchSig 0.6.1 (`solve`, `show`, `explain`, `verify --on`, `record --on`, and `compose`). Use when asked to find minimal fixes for rule violations, compare design options, diagnose why a design change is infeasible, or plan a safe refactor/migration.
compatibility: Requires a single archsig 0.6.1 binary (semantics archsig/0.6.0) matching the host OS/CPU and sibling `../_shared/` directory. No Python runtime required for core operation.
---

# ArchSig Design Explore

Explore and compare valid design alternatives, minimal repairs, future-requirement resilience, boundary-preserving internal replacements, and staged migrations using ArchSig 0.6.1 (`solve`, `verify --on`, `record --on`, `show`, `explain`, and `compose`).

## 1. Resolve the CLI Binary and Workspace

Follow the 3-step binary resolution (`$ARCHSIG_BIN` -> `"$skill/../../bin/archsig"` -> `command -v archsig`) and confirm `archsig version` reports `semantics: "archsig/0.6.0"` (details: [Core Rules](../_shared/references/core-rules.md#1-binary-resolution-and-workspace-separation)). Never build the binary from source if missing.

- **Reuse an existing workspace** whenever available.
- **If no workspace exists yet**, confirm the 4-tuple with the user (current baseline, preserved `invariant required`, permitted `change` / `fix` boundaries, and exploration goal) and initialize a minimal separated workspace (`--root "$repo" --dir "$work/ws"`) before exploring.

## 2. Shared References to Load as Needed

- [Core Rules](../_shared/references/core-rules.md): Layer separation, 5 non-confusion rules, 4 HumanGates
- [Advanced Modeling Patterns](../_shared/references/advanced-patterns.md): Coupled non-regression repair, 3+ branch higher-order PR merging, impossibility proofs, and pre-implementation design selection
- [Goal Routing and SHIGURE Operation](../_shared/references/shigure-routing.md): Choosing the right `solve` / `compose` flags for each design question
- [Unified Inputs and DSL](../_shared/references/inputs-and-dsl.md): Authoring `change` (`fix`, `allow ... [cost C]`, `goal`, `invertible`), `expose`, `correspondence`, `migration`
- [CLI Workflow](../_shared/references/cli-workflow.md): Handle chaining (`h#0`), exit codes, `UndeterminedCode` recovery, `--limit KEY=N`

## 3. Design Exploration Workflow

### Step 1: Model the Permitted Design Space (`*.law`)

Keep preserved constraints and permitted edits cleanly separated:

- **Preserved rules**: `invariant required` (never weaken or remove without human approval at `review_constraints_or_scope`).
- **Permitted changes (`change`)**: Explicitly `fix` immutable slots/interfaces and list only modifiable slots in `allow` (optionally with `cost C`, `goal`, or `invertible`). Never put a `fix`ed field in `allow`. Always prime post-change targets (`x.f'`) inside `goal` / `invertible` (unprimed `x.f` constrains pre-change state and triggers `goal_references_pre_state_of_allowed_slot`).
- **Boundaries & migrations (when applicable)**: Declare `expose` for public API boundaries, `correspondence` for cross-module links, and `migration` (`phase`, `step`, `bridge`, `max_steps`) for staged rollouts.

Validate before computing:

```sh
"$cli" fmt --workspace "$ws/archsig.workspace" --check
"$cli" status --workspace "$ws/archsig.workspace" --freshness
```

### Step 2: Run the Targeted Exploration Command

Pick the command chain matching the user's design question (never select internal solver backends manually):

- **Pre-edit regression guard on intuitive local fixes (`--why-not`) & minimal zero-regression repair**:
  ```sh
  # Test an intuitive local fix BEFORE editing code to catch coupled-invariant regressions:
  "$cli" solve --workspace "$ws/archsig.workspace" --change <Law.chg> --snapshot <snap> --why-not s.slot=val,... -H
  # Synthesize zero-regression candidates (minimal-delta candidates rank first; pass `--each-violating` to repair multiple independent violating subjects in a single composed handle, or follow emitted `--bind` next_actions):
  "$cli" solve --workspace "$ws/archsig.workspace" --change <Law.chg> --snapshot <snap> [--law-module <Mod>] [--bind p=@<snap>/<subj> | --each-violating]
  ```
- **Reuse prior Ariadne/movable-image certificates (`--from`, with optional scope tightening or new requirement direction)**:
  ```sh
  "$cli" solve --workspace "$ws/archsig.workspace" --from <prev_handle> [--allow-scope <SLOTS> | --freeze <SLOTS> | --change <Law.chg>] [--req-dir k=v]...
  ```
- **Minimal change scope / cost Pareto frontier** (`scope` minimizes modified slot count `|scope|`; `cost` minimizes weighted `allow ... cost C`; works on linear equalities, `Q` linear inequalities, and discrete/finite domains, and constant-folds `fix`ed nonlinear invariants):
  ```sh
  "$cli" solve --workspace "$ws/archsig.workspace" --change <Law.chg> --snapshot <snap> --optimize scope
  "$cli" solve --workspace "$ws/archsig.workspace" --change <Law.chg> --snapshot <snap> --optimize cost
  "$cli" solve --workspace "$ws/archsig.workspace" --change <Law.chg> --snapshot <snap> --optimize scope,cost
  # Materialize a concrete patch from Pareto point #0 before running `verify --on` (never pass a `pareto_point` handle directly to `verify --on`):
  "$cli" solve --workspace "$ws/archsig.workspace" --from <pareto_handle>#0
  ```
- **Future-requirement resilience & alternative law comparison** (`--future-req` is repeatable, accepts cross-module `RoadmapMod.future_invariant`, and supports `--rational-relax` for `Z` schemas):
  ```sh
  "$cli" solve --workspace "$ws/archsig.workspace" --change <Law.chg> --snapshot <snap> \
    --future-req <Law.future_invariant> [--future-req <RoadmapMod.req2>] [--req-dir k=v] [--compare-law <AltLaw>] [--rational-relax]
  ```
- **Prove infeasibility (SNF integer obstructions, Farkas IIS, Hensel local obstructions)**:
  ```sh
  "$cli" solve --workspace "$ws/archsig.workspace" --change <Law.chg> --snapshot <snap> --diagnose [--rational-relax]
  ```
- **Higher-order PR merging / boundary-preserving internal replacement / visibility / staged migration / abstraction comparison**:
  ```sh
  "$cli" compose --workspace "$ws/archsig.workspace" --merge <h1#0> <h2#0> [<h3#0> ...] [--law-module <Mod>]
  "$cli" compose --workspace "$ws/archsig.workspace" --internal-replace --expose <Law.pub> --before-law <ModA> --after-law <ModB> --snapshot <snap>
  "$cli" compose --workspace "$ws/archsig.workspace" --visibility --expose <Law.pub> --change <Law.chg> --snapshot <snap>
  "$cli" compose --workspace "$ws/archsig.workspace" --migrate <Law.mig> [--correspondence <Law.c>] --max-steps N --snapshot <snap>
  "$cli" compose --workspace "$ws/archsig.workspace" --compare-reading --coarse <ModA> --fine <ModB> [--coeff-target Fp(2)]
  ```

### Step 3: Inspect, Re-Verify, and Optionally Materialize Candidates

For each feasible candidate handle (`h_sol_XXXXXX#0`, `#1`, ...):

```sh
"$cli" show --workspace "$ws/archsig.workspace" <handle>#0 --evidence
"$cli" explain --workspace "$ws/archsig.workspace" <handle> -H
"$cli" verify --workspace "$ws/archsig.workspace" --on <handle>#0
# Optional: materialize as a `proposed` snapshot (never pollutes `observed` facts):
"$cli" record --workspace "$ws/archsig.workspace" --map maps/<target>.archmap --on <handle>#0 --snapshot cand_0
```

- Remember **Non-Confusion Rule #4**: Multiple feasible candidates return `established`, not `refuted`—present the options rather than picking silently.
- Remember **Non-Confusion Rule #3**: If `solve` returns `undetermined` (e.g., `nonlinear_point_existence_out_of_scope` or `integer_inequality_out_of_scope`), report the exact boundary instead of approximating; only pass `--rational-relax` when the user explicitly wants rational comparison.

### Step 4: Present Trade-Offs and Pause for Human Decision

Deliver a structured comparison table and pause at the appropriate `HumanGate`:

1. **`choose_among_solutions`**: Compare valid candidates (`h#0, h#1, ...`) by modified fields, scope/cost, and future-requirement resilience.
2. **`review_constraints_or_scope`**: When `refuted` (with `empty_witness`, MUS, `hensel_local_obstruction`, `tower_lim1_obstruction`, or `derived_intersection_tor1_nonzero`) or `undetermined` (`resource_limit_exceeded` -> show `limit_name` / `observed` before tuning `--limit KEY=N`), ask which invariant, `fix` boundary, or limit to revise.
3. **Post-approval path (Non-Confusion Rule #5)**: Model re-evaluation (`exact_algebraic_model`) is not a real-code proof. After the user selects a design and edits real source code, re-verify via [archsig-diff-check](../archsig-diff-check/SKILL.md) (`v2 extends v1`, `diff`, and real tests).
