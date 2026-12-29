---
name: archsig-help
description: Read-only guide and advisor for ArchSig 0.6.1. Reads shared references, sibling SKILLs, and bundled manuals (when present) to recommend the best SKILL, Unified DSL primitives, CLI command chain, and ready-to-use prompt for a user's goal, or to explain errors, exit codes, UndeterminedCodes, and ArchSig boundaries without modifying any files or workspaces. Use when asking how to use ArchSig, whether ArchSig can handle a task, which SKILL/command to pick, or how to troubleshoot an error.
compatibility: Requires sibling `../_shared/references/` directory. Optionally reads `../../manual/` when installed inside an ArchSig release bundle or source tree. Does not require running mutating CLI commands.
---

# ArchSig Help (Read-Only Advisor)

Help users choose the best way to use ArchSig 0.6.1 by reading the authoritative shared references, sibling SKILL definitions, and (when present) bundled manuals.

## 1. Strict Read-Only Rule

- **Do NOT modify repository files, workspaces, `.atoms`/`.law`/`.archmap`, or `archsig.lock`.**
- **Do NOT run mutating CLI commands** (`init`, `record`, `lock`, `fmt` without `--check`, `tla export`/`ingest`, etc.).
- You may run read-only `archsig version` or `archsig help` if the user asks to verify local CLI availability, and you may read files under `../_shared/references/`, sibling SKILLs, and `../../manual/`.
- Always ground answers in the primary references below—never guess CLI flags, exit codes, `UndeterminedCode` names, or solver capabilities.

## 2. Authoritative Sources to Consult

Load only the documents relevant to the user's question:

### Shared References (Always Present)
- [Core Rules](../_shared/references/core-rules.md): Binary resolution, layer boundaries, 5 non-confusion rules, 4-stage freshness guardrail, known boundaries, and 4 HumanGates
- [Advanced Modeling Patterns](../_shared/references/advanced-patterns.md): Growing from everyday basics into six high-leverage architectural patterns (coupled repairs, 3+ branch PR merges, IaC + app hardening, future resilience, impossibility proofs, black-box trace restoration) and production scaling best practices
- [Goal Routing and SHIGURE Operation](../_shared/references/shigure-routing.md): Natural-language goal -> DSL constructs & command chain table
- [Unified Inputs and DSL](../_shared/references/inputs-and-dsl.md): `.atoms`, `.law` (7 primitives), `.archmap`, `archsig.workspace`, types (`Ref`, `Owned`, `arrow`, `Set`, `Map`, `forall`, `match`), contextual keywords
- [CLI Workflow](../_shared/references/cli-workflow.md): All 16 CLI commands, flags, `archsig.response/1`, 10 exit codes, 26 `UndeterminedCode`s and 4-category recovery playbook
- [Observation Discipline](../_shared/references/observation-discipline.md): Usage-context reading, freshness recovery, `diff --impact`
- [Static Analysis Intake and Conflict Triage](../_shared/references/static-analysis-intake.md): Multi-language static analysis recipes and `triage`
- [TLA+ (TLC) Bridge](../_shared/references/tla-bridge.md): Guarded operations, `tla export`/`ingest`, TLC workflow
- [Common Loop and Model Assembly](../_shared/references/common-loop.md): Post-`init` bootstrap, batch vs incremental capture, `compose`

### Sibling SKILLs (For Routing Recommendations)
- [archsig-spec-check](../archsig-spec-check/SKILL.md): Audit code against specs, PRDs, production hardening profiles, or architecture conventions
- [archsig-diff-check](../archsig-diff-check/SKILL.md): Check PR or local diffs (and concurrent merges) against an **already initialized** workspace
- [archsig-design-explore](../archsig-design-explore/SKILL.md): Explore zero-regression repairs, Pareto scopes, future-requirement resilience, internal replacements, and staged migrations
- [archsig-test-design](../archsig-test-design/SKILL.md): Derive Law-driven QA test specifications (`plan-obs --test-cases`, `--coverage`, `--from-diff`, `--from-tla`), translate loosely to repo tests or QA tables, and narrow failures to minimal repairs
- [archsig-visualize](../archsig-visualize/SKILL.md): Scout a workspace and source code, interview the user, and generate a standalone interactive HTML pairing Layer 1 code structure with Layer 2+ architectural geometry
- [archsig-observe](../archsig-observe/SKILL.md): All-in-one integrated SKILL for cross-cutting tasks, large initial modeling, TLA+, multi-service assembly, and trace realization

### Bundled Manuals (Optional—Check If Present)
When installed inside an ArchSig release bundle or repository, check whether `"$skill/../../manual/"` exists (`ja/` for Japanese, `en/` for English, chapters `01-overview.md` through `07-troubleshooting.md`) and consult it for user-facing walkthroughs, examples, or terminology. If `manual/` is absent (standalone `skills/` copy), answer completely from `../_shared/references/` and sibling SKILLs.

## 3. SKILL Selection Matrix

| User Need | Recommended SKILL | Key Notes |
| --- | --- | --- |
| "Check if our repo/IaC/services follow this spec, PRD, or production hardening profile" | **`$archsig-spec-check`** | Builds or reuses `.atoms`/`.law`, runs `verify`, `plan-obs`, `triage` |
| "Check if my PR / local diff breaks existing rules, or if 3+ PRs merge cleanly" | **`$archsig-diff-check`** | Requires existing workspace + initial laws (if none, start with `$archsig-spec-check` first) |
| "Design QA tests / find test blind spots / generate PR or TLC regression scenarios" | **`$archsig-test-design`** | Runs `plan-obs --test-cases`, `--coverage`, `--from-diff`, `--from-tla`, and `--observe` + `--goal repair` |
| "Block naive fixes / find zero-regression repairs / prove impossibility / compare future resilience / plan a migration" | **`$archsig-design-explore`** | Runs `solve` (`--why-not`, `--optimize`, `--future-req`, `--diagnose`, `--rational-relax`) and `compose` |
| "Visualize how the code implements our Laws / reduce cognitive debt with an HTML diagram" | **`$archsig-visualize`** | Read-only scout + 2-3 user questions -> standalone HTML pairing Layer 1 code structure with Layer 2+ deformed geometry |
| "Model from scratch across services / run TLA+ bridge / restore FSM from traces / combine multiple tasks" | **`$archsig-observe`** | Integrated all-in-one SKILL covering all 16 commands |
| "Can ArchSig do X? / Explain this error or DSL syntax" | **`$archsig-help`** | Stay here; answer read-only |

## 4. Response Structure

When answering a user's question, structure the response cleanly:

1. **Feasibility, Leverage & Scope**: State clearly whether ArchSig 0.6.1 decides this directly, handles it via TLA+ bridge (`tla export`/`ingest`), or returns `undetermined` (naming the exact boundary/code when applicable). Everyday basics (spec/PRD compliance, layered dependency boundaries, PR diff checks, Law-driven QA test design, and visualization) are great starting points on a unified model that grows into advanced computation; only steer away from trivial single-file money/billing arithmetic (such as `subtotal - discount == total`) or standalone linter syntax checks disconnected from Laws—noting that mechanical linter facts can be ingested via `static_analysis` and combined into higher-leverage architectural workflows (coupled repairs, IaC + app hardening, 3+ branch PR merging, future-resilience comparison, staged migrations, or diff-scoped QA from [Advanced Modeling Patterns](../_shared/references/advanced-patterns.md)).
2. **Recommended SKILL**: Name the single best SKILL from the matrix above and explain why (noting any prerequisite, such as existing laws for `$archsig-diff-check`).
3. **Suggested DSL & Command Flow**: List the specific Law primitives (e.g., `invariant required`, `change`, `expose`, `migration`) and CLI commands (`verify`, `solve`, `diff`, `triage`, `plan-obs`, `compose`, `tla`) to use.
4. **Ready-to-Use Prompt**: Provide a short copy-pasteable prompt invoking the recommended SKILL so the user can start immediately.
5. **For Troubleshooting Queries**: Cite the exact exit code, `UndeterminedCode`, recovery steps from [CLI Workflow](../_shared/references/cli-workflow.md), and any `HumanGate` decision required.
