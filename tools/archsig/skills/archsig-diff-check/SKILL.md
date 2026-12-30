---
name: archsig-diff-check
description: Check whether a pull request or local code diff conforms to existing ArchSig 0.6.1 design rules and measure its impact. Requires an already initialized ArchSig workspace with schemas, laws, and maps; if none exists, stops and guides the user to create initial laws and workspace first instead of guessing. Runs freshness detection, `diff --impact --changed-diff -` / `--changed -` (with unmodeled path detection), 4-stage lock recovery, incremental `v2 extends v1` observation, `verify --from-diff` / `verify`, `diff`, and optional `compose --merge`.
compatibility: Requires a single archsig 0.6.1 binary (semantics archsig/0.6.0) matching the host OS/CPU, an existing ArchSig workspace, and sibling `../_shared/` directory. No Python runtime required for core operation.
---

# ArchSig Diff Check

Verify whether a pull request or local diff preserves existing design rules, report impacted laws and regressions, and keep anchor freshness strictly accurate.

## 0. Prerequisite Gate: Existing Workspace Required (Hard Stop)

This SKILL **assumes an ArchSig workspace is already set up** for the target repository (`archsig.workspace` with registered `schemas`, `laws`, and `maps`, plus a baseline snapshot).

Before running any analysis, locate the workspace (user-supplied path or repository-associated workspace) and verify it is populated:

1. If **`archsig.workspace` does not exist**, OR if `schemas`, `laws`, or `maps` are empty (`missing_inputs`):
   - **Do NOT invent laws, schemas, or ad-hoc observations on your own.**
   - **Stop immediately** and inform the user that `archsig-diff-check` requires an existing ArchSig workspace with initial laws and baseline observations.
   - Guide the user to either:
     - Provide the path to an existing `archsig.workspace`, OR
     - Create the initial laws and baseline workspace first using [archsig-spec-check](../archsig-spec-check/SKILL.md) (from specs/PRDs/coding rules) or [archsig-observe](../archsig-observe/SKILL.md) (full modeling), then re-run `$archsig-diff-check`.

## 1. Resolve the CLI Binary

Follow the 3-step binary resolution (`$ARCHSIG_BIN` -> `"$skill/../../bin/archsig"` -> `command -v archsig`) and confirm `archsig version` reports `semantics: "archsig/0.6.0"` (details: [Core Rules](../_shared/references/core-rules.md#1-binary-resolution-and-workspace-separation)). Never build the binary from source if missing.

## 2. Shared References to Load as Needed

- [Core Rules](../_shared/references/core-rules.md): 4-stage freshness recovery guardrail, 5 non-confusion rules, 4 HumanGates
- [Advanced Modeling Patterns](../_shared/references/advanced-patterns.md): 3+ branch higher-order PR merges, low-churn snapshot base origins for tight `--from-diff` scoping, and production CI practices
- [Observation Discipline](../_shared/references/observation-discipline.md): `line_shifted` vs `stale_content`, `--relocate` vs `--rehash --anchor`, `diff --impact`
- [CLI Workflow](../_shared/references/cli-workflow.md): `status`, `lock`, `record`, `verify`, `diff`, `compose --merge`, exit codes

## 3. PR / Local Diff Check Workflow

### Step 1: Identify Changed Files

Determine the changed file list (relative to `--root`) from the user's request, `git status` / `git diff --name-only`, or PR diff metadata. Exclude test-only changes from `observed` facts unless they affect lock anchors.

### Step 2: Detect Freshness Drift and Impacted Laws

```sh
"$cli" status --workspace "$ws/archsig.workspace" --root "$repo" --freshness
# Prefer hunk-level precision via unified diff so edits outside anchored line ranges do not trigger false fanout:
git -C "$repo" diff -U0 | "$cli" diff --workspace "$ws/archsig.workspace" --root "$repo" --impact --changed-diff -
# Or pass changed file paths:
# git -C "$repo" diff --name-only | "$cli" diff --workspace "$ws/archsig.workspace" --root "$repo" --impact --changed -
```

- Review `impacted_law_decl`, `unmodeled_changed_path` (changed files with no anchor in `.archmap`), and drifted anchors (`line_shifted`, `stale_content`).
- If no observed anchors or modeled modules are impacted and freshness is clean, report that explicitly along with every `unmodeled_changed_path` entry.

### Step 3: Execute Strict 4-Stage Freshness Recovery

Never overwrite `stale_content` anchors blindly. Follow [Core Rules §4](../_shared/references/core-rules.md#4-4-stage-freshness-recovery-guardrail):

1. **Pure line shifts (`line_shifted`)**: Run `archsig lock --workspace "$ws/archsig.workspace" --root "$repo" --relocate` to update line ranges atomically.
2. **Content changes (`stale_content`)**: Inspect each drifted anchor in the actual source diff:
   - **If observed semantics/values changed** -> record a new incremental snapshot inheriting the baseline:
     ```sh
     "$cli" record --workspace "$ws/archsig.workspace" --root "$repo" \
       --map maps/<target>.archmap --snapshot <v_next> --extends <v_base> \
       --origin <origin_id> --mode observed --via <static_analysis|llm_candidate> \
       --at <rel/path:L1-L2> --subject <id:Type> --set ...
     ```
   - **Only if verified semantically unchanged** (e.g., comment/formatting edit) -> rehash that exact anchor only:
     ```sh
     "$cli" lock --workspace "$ws/archsig.workspace" --root "$repo" \
       --rehash --anchor "rel/path:L1-L2"
     ```
   - **Never run bare `archsig lock --rehash` without `--anchor`** unless a human explicitly reviewed and approved all drifted anchors.
3. **New production entities/edges introduced by the diff**: Record them into `<v_next>` with accurate provenance (`static_analysis` vs `llm_candidate`) and 1-based line anchors.

### Step 4: Re-Verify and Compare Revisions

```sh
"$cli" fmt --workspace "$ws/archsig.workspace" --check
"$cli" status --workspace "$ws/archsig.workspace" --root "$repo" --freshness
# If Step 3 updated `.archmap` (via `record` or `--relocate`), refresh the `diff --impact` handle
# so `verify --from-diff` matches the current `ir_digest` (otherwise it fails closed with `stale_diff_handle`):
git -C "$repo" diff -U0 | "$cli" diff --workspace "$ws/archsig.workspace" --root "$repo" --impact --changed-diff -
# Single-pass incremental re-verification using the latest `diff --impact` handle (accepts `--baseline <v_base_verify_handle>` across `extends` ancestors; skips baseline when 0 invariants are unaffected):
"$cli" verify --workspace "$ws/archsig.workspace" --root "$repo" --snapshot <v_next> --from-diff <h_dif> [--baseline <h_ver_base>] -H
# Or full verification on the new snapshot (`--locked` scopes anchor freshness checks to `<v_next>` and its `extends` ancestor chain):
"$cli" verify --workspace "$ws/archsig.workspace" --root "$repo" --snapshot <v_next> --locked -H
"$cli" diff --workspace "$ws/archsig.workspace" --root "$repo" <v_base> <v_next>
```

- **Concurrent PR merge check (2 or 3+ branches, optional)**: When checking whether two or more disjoint PR change plans (`solve` handles `h1#0`, `h2#0`, `h3#0`, ...) commute and avoid higher-order global invariant violations (pass `--law-module <SharedBase>` to check partial compatibility against a shared base Law), run:
  ```sh
  "$cli" compose --workspace "$ws/archsig.workspace" --merge <h1#0> <h2#0> [<h3#0> ...] [--law-module <Mod>]
  ```

### Step 5: Report the Diff Verdict

Summarize clearly for PR review or pre-commit check:

1. **Changed files, unmodeled paths, & impacted laws** (`diff --impact`).
2. **Freshness & snapshot delta**: Anchors relocated, anchors rehashed individually, and facts updated in `<v_next> extends <v_base>`.
3. **Regression verdict**: Output of `verify --from-diff <h_dif>` / `verify <v_next>` and `diff <v_base> <v_next>` (new violations with `path:L1-L2`, resolved violations, or `established` with no regressions).
4. **Human gates / next steps**:
   - If `via llm_candidate` readings were added -> flag `confirm_observation`.
   - If regressions were found and the user wants repair options -> hand off to [archsig-design-explore](../archsig-design-explore/SKILL.md).
   - If the user wants a minimal QA regression test suite scoped to the impacted laws -> hand off to [archsig-test-design](../archsig-test-design/SKILL.md) (`plan-obs --test-cases --from-diff <h_dif>`).
   - Remind that model verification (`exact_algebraic_model`) complements but does not replace running real tests.
