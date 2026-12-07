# Chapter 3: Using the Bundled SKILL (`archsig-observe`)

[<- Chapter 2: Quickstart](02-quickstart.md) | [Back to Contents](README.md) | [Next: Inputs & Outputs ->](04-inputs-and-outputs.md)

## 1. Why Use the Bundled SKILL and How to Install It

Modeling real codebases demands strict separation between observed code facts, unverified hypotheses, and desired design laws. `skills/archsig-observe/SKILL.md` enforces these invariants systematically across all 16 CLI commands, prevents test files or guessed defaults from polluting observations, and guards anchor freshness with `archsig.lock`.

### Installing Into Major AI Coding Agents

From an extracted release bundle `$bundle`, copy or link `skills/archsig-observe/` into your agent's skill directory:

- **OpenAI Codex / Claude Code / generic workspaces**: place `skills/archsig-observe/` (including `agents/openai.yaml` for default prompt metadata) under `.codex/skills/archsig-observe` (or `$CODEX_HOME/skills/archsig-observe`), `.claude/skills/archsig-observe`, or your tool's equivalent skills root.
- **3-step CLI resolution**: When invoked outside the extracted bundle, the SKILL resolves `cli` in order: (1) explicit path or `$ARCHSIG_BIN` -> (2) bundle-relative `"$skill/../../bin/archsig"` -> (3) `command -v archsig` on `$PATH`, and verifies `format: "archsig.response/1"` and `semantics: "archsig/0.6.0"` via `archsig version`. If missing or incompatible in all three locations, it reports unverified and stops without compiling from source.

## 2. Four-Part Framing and Example Prompt

At the start of a task, the SKILL structures the request into four explicit parts while keeping `--root` (target repository) separate from `$work` (writable ArchSig workspace):

1. **Current implementation**: Which operations, shared state, and files belong to the fixed revision.
2. **Preserved design rules (`invariant required`)**: Behavioral specifications that must remain true before and after change.
3. **Permitted edits (`change`)**: Which fields/parameters may vary and which must remain `fix`ed.
4. **Target goal**: Verification, minimal repair search, Pareto optimization, multi-PR merging, staged migration, or future-requirement robustness.

```text
Use $archsig-observe with repo=<target-repo-path> (--root) and a separate writable workspace work=<output-dir>.
Preserve: forbid dependencies from Domain to Infra layers and keep module fan-out within each layer limit.
Allow: rerouting dependency edges (`from` stays `fix`ed). Record parser/linter outputs via `static_analysis`, direct code readings via `llm_candidate`, and run verify / triage / solve.
```

## 3. Standard Four-Step Workflow (Scale & Freshness Discipline)

1. **Resolve binary & bootstrap workspace**: Verify `archsig version` (`semantics: "archsig/0.6.0"`), keep `--root` separate from `$work`, and run `archsig init --name ... --root ... --dir "$work/ws"`. Because `init` creates an empty `archsig.workspace` (`schemas []; laws []; maps [];`), register your initial `.atoms`, `.law`, and `.archmap` files in `archsig.workspace` before invoking `archsig record` or compute commands.
2. **Scale-appropriate capture & provenance separation**:
   - **Incremental deltas**: use single `archsig record` (instant type-checking and atomic `archsig.lock` updates).
   - **Bulk initial capture (50–100+ subjects / static-analyzer exports)**: extract structured spans from Rust / TypeScript / Python / Go analyzers or OpenAPI/SQL schemas directly into `.archmap` or JSONL (`archsig record --batch -`), then run `fmt` -> `lock` -> `status --freshness`. Label parsed compiler/AST/linter outputs `via static_analysis`, direct LLM inspection or grep matches `via llm_candidate` (conflicting claims in `--candidate`), and confirmed spec rules `specification via human_adopted`. Exclude test code from `observed`; contextual keywords (`version`, `limit`, `cost`, etc.) work natively as field names.
3. **Verify, solve, chain handles, and bridge to TLA+**: Run `fmt --check` and `status --freshness`, then `verify` / `solve` / `compose` / `triage` / `plan-obs` / `diff`. Inspect artifacts via `show <handle>#0 --evidence`, chain handles (`verify --on h#0`, `compose --merge`, `plan-obs --from`), and bridge `when`-guarded state transitions via `tla export` -> TLC -> `tla ingest` (adding `--jobs N` keeps stdout and `evidence.json` byte-identical to `N=1`).
4. **4-stage freshness recovery & post-edit diffing**:
   - After code edits: (1) run `status --freshness` and `diff --impact`; (2) run `lock --relocate` for `line_shifted` anchors; (3) inspect every `stale_content` anchor individually—record `v2 extends v1` if behavior/values changed, or rehash only verified unchanged anchors via `archsig lock --rehash --anchor "rel/path:L1-L2"` (never run bare `--rehash` without `--anchor` silently); (4) review `proof_scope` (`exact_algebraic_model` vs `bounded_model_check`), edit real code after human approval, and verify with `archsig diff v1 v2` and tests.

## 4. Bundled References and Smoke Verification

Load only the reference needed from `skills/archsig-observe/references/`:

- `cli-workflow.md` (all 16 commands, 10 exit codes, 4-category recovery for 26 `UndeterminedCode`s) / `inputs-and-dsl.md` (Unified DSL syntax, 7 primitives, `Ref`/`Owned`/`arrow`/`Set`/`Map`/`forall`/`match`) / `shigure-routing.md` (goal-to-command routing) / `static-analysis-intake.md` (Rust/TS/Python/Go/OpenAPI/SQL recipes & `triage`) / `observation-discipline.md` (usage context & 4-stage lock recovery) / `tla-bridge.md` (exportable subset, TLC invocation, `TlcCheckRecord`, 4 ingestion outcomes) / `common-loop.md` (scale-based capture & `compose`)

Run `verify-assets.sh` in an isolated temp directory to verify every fixture and contract without Python or `jq`:

```sh
sh "$skill/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

## 5. Four Human Decision Gates (`HumanGate`)

Whenever automated computation reaches a point requiring engineering or policy judgment, ArchSig returns one of four typed gates in `next_actions[]` (`action: "ask_human"`):

| Gate | Human Decision Required |
| --- | --- |
| `adopt_required_law` | Whether to promote an observed convention or optional hypothesis into an enforced `required invariant`. |
| `confirm_observation` | Which conflicting source reading or `llm_candidate` value reflects the actual code after inspecting the cited lines. |
| `review_constraints_or_scope` | Which invariant, repair scope, bounded model-check bound, or resource limit to adjust on `refuted` or `undetermined`. |
| `choose_among_solutions` | Which candidate solution (`#0, #1, ...`), minimal edit scope, or next observation plan to adopt. |
