# Chapter 3: Using the Bundled SKILL (`archsig-observe`)

[<- Chapter 2: Quickstart](02-quickstart.md) | [Back to Contents](README.md) | [Next: Inputs & Outputs ->](04-inputs-and-outputs.md)

## 1. Why Use the Bundled SKILL as the Primary Entry Point

Modeling real codebases demands strict separation between observed code facts, unverified hypotheses, and desired design laws. `skills/archsig-observe/SKILL.md` enforces these invariants systematically across all 15 CLI commands, prevents test files or guessed defaults from polluting observations, and keeps provenance synchronized with `archsig.lock`.

## 2. Four-Part Problem Framing

At the start of a task, the SKILL structures the user's request into four explicit parts:

1. **Current implementation**: Which operations, shared state, and files belong to the target revision.
2. **Preserved design rules (`invariant required`)**: Behavioral contracts and specifications that must remain true before and after change.
3. **Permitted edits (`change`)**: Which fields/parameters may vary and which invariants/fields must remain `fix`ed.
4. **Target goal**: Verification, minimal repair search, Pareto optimization, multi-PR merging, staged migration, or future-requirement robustness.

## 3. Standard Four-Step Workflow

1. **Pin bundle and workspace**: Confirm `archsig version` (`semantics: "archsig/0.6.0"`), separate the target repo `--root` from the writable `$work` directory, and run `archsig init` or `status`.
2. **Read source context & author Unified DSL inputs**: Tag real static-analyzer outputs with `--via static_analysis`, direct LLM code readings with `--via llm_candidate`, and accepted specifications with `specification via human_adopted`. Write observations safely through `archsig record` with instant schema type-checking and exclusive file locking.
3. **Verify, solve, and chain handles**: Check `fmt --check` and `status --freshness`, run `verify` / `solve` / `compose` / `triage` / `plan-obs`, inspect evidence via `show <handle> --evidence`, and chain returned candidate handles (`verify --on h_...#0`, `compose --merge h1#0 h2#0`, `plan-obs --from h_...`).
4. **Interpret scope, apply code edits, and diff**: Respect `proof_scope` (`exact_algebraic_model` vs `bounded_model_check`), record post-edit facts in a new snapshot `v2 extends v1`, and run `archsig diff v1 v2` (or `diff --impact`) to confirm improvement without regressions.

## 4. Four Human Decision Gates (`HumanGate`)

Whenever automated computation reaches a point requiring engineering or policy judgment, ArchSig returns one of four typed gates in `next_actions[]` (`action: "ask_human"`):

| Gate | Human Decision Required |
| --- | --- |
| `adopt_required_law` | Whether to promote an observed convention or optional hypothesis into an enforced `required invariant`. |
| `confirm_observation` | Which conflicting source reading or `llm_candidate` value reflects the actual code after inspecting the cited lines. |
| `review_constraints_or_scope` | Which invariant, repair budget, or resource limit to relax when `solve` returns `refuted` or `undetermined`. |
| `choose_among_solutions` | Which candidate solution (`#0, #1, ...`), minimal edit scope, or next observation plan to adopt. |
