---
layout: archsig.njk
lang: en
navSection: skills
docsLayout: true
title: "Bundled SKILLs — ArchSig v0.6.0"
heading: "6 Bundled AI Agent SKILLs & Visualization"
eyebrow: "PRODUCT // BUNDLED SKILLS"
description: "Choose from 6 bundled AI agent SKILLs for ArchSig v0.6.0—including a decision matrix, setup guide, HumanGates, and interactive standalone HTML visualization via archsig-visualize."
order: 204
llmsLabel: "ArchSig Bundled SKILLs (EN)"
---

Modeling real codebases demands strict separation between observed code facts, unverified hypotheses, and desired design laws. ArchSig {{ site.archsigVersion }} ships **6 bundled SKILLs** backed by a shared reference foundation (`skills/_shared/`) that drive all 16 CLI commands systematically, keep test code out of observations, guard anchor freshness with `archsig.lock`, and pause at explicit human decision gates.

## 1. Decision Matrix: Choosing the Right SKILL

| What You Want to Do | Recommended SKILL | Category & Prerequisite | Primary Commands |
| --- | --- | --- | --- |
| *"Can ArchSig do X? Which SKILL, DSL primitive, or command should I use?"* | **`archsig-help`** | Advisor (**read-only**, modifies no files) | `version`, `help` |
| *"Check if our repo conforms to this spec, PRD, architecture rule, or coding guideline"* | **`archsig-spec-check`** | Specialized (daily dev) | `init`, `record`, `verify`, `plan-obs`, `triage` |
| *"Check if my PR or local diff breaks existing rules or causes freshness drift"* | **`archsig-diff-check`** | Specialized (**requires existing workspace**; stops and guides setup if missing) | `status --freshness`, `diff --impact`, `lock`, `record`, `verify`, `compose --merge` |
| *"Find minimal repairs, compare design options, check future-req resilience, or plan a migration"* | **`archsig-design-explore`** | Specialized (daily dev) | `solve` (`--optimize`, `--future-req`, `--diagnose`, `--why-not`), `verify --on`, `compose` |
| *"Visualize how our codebase implements its Laws in an interactive HTML diagram"* | **`archsig-visualize`** | Specialized (**read-only** on code & model; outputs standalone HTML) | Read-only `status`, `verify`, `show`, `explain`, `diff` |
| *"Model a system from scratch, run TLA+ (TLC) round-trips, assemble services, or combine workflows"* | **`archsig-observe`** | Integrated (all-in-one, all 16 commands) | Full 16-command suite + `tla export` / `ingest` |

## 2. Spotlight: `archsig-visualize` (Layer 1 Code + Layer 2+ Geometry)

`archsig-visualize` turns an ArchSig workspace (`.atoms`, `.law`, `.archmap`, verdicts) and real source code into a **single self-contained interactive HTML file** (inline CSS, inline SVG, inline vanilla JS—zero external CDN dependencies) designed to reduce cognitive debt.

### Core Principle: Always Pair Two Linked Layers

Every generated diagram pairs abstract architectural geometry with concrete source code through **mandatory vertical bidirectional links**:

```text
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 2+ — Architectural Geometry & Laws (Deformed, Intuition-First)    │
│  Tiers as stacked strata · Boundaries as walls/gates · Invariants as    │
│  locks/bridges · Flows as directed rivers · Violations as alert cracks  │
└───────────────────────────────────▲─────────────────────────────────────┘
                                    │ Bidirectional hover & click linking
                                    ▼
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 1 — Concrete Code Structure (Familiar Engineering View)           │
│  Class / type diagrams · Function call graphs · Module dependency maps  │
│  + Inspector Drawer with real source snippets (path:L1-L2) & ArchMap    │
└─────────────────────────────────────────────────────────────────────────┘
```

- **Selecting or hovering a Layer 2+ element** highlights the supporting Layer 1 classes, functions, and edges and opens real source snippets in the Inspector Drawer.
- **Selecting or hovering a Layer 1 code element** highlights the Layer 2+ geometry, boundaries, and Laws it participates in.
- **Honesty and traceability**: Engineering vocabulary leads the canvas (5–15 curated nodes per layer, plus a 2–4 step Guided Tour and Overview Summary Card), while formal Law expressions and ArchMap records live in collapsible inspector panels. Unobserved (`missing`) areas are never painted green/"OK".

### 5-Step Read-Only Visualization Workflow

1. **Scout First (Read-Only)**: Reads `archsig.workspace`, `*.atoms`, `*.law`, `*.archmap`, and referenced source files (`@ "rel/path:L1-L2"`) before asking any questions.
2. **Scout-Informed Interview (2–3 Questions)**: Summarizes findings and asks for **Scope**, **Layer 2+ Lens** (*Boundary & Tier Map*, *Law-to-Code Tour*, *State / Data Flow Geometry*, or *Tension / Change Impact Map*), and **Layer 1 Code View** (*class/type*, *call graph*, or *module dependency*).
3. **Deform & Curate**: Organizes nodes into purposeful spatial metaphors with zero fabricated code or verdicts.
4. **Generate Standalone HTML**: Writes `$ws/views/<topic-slug>.html` (never modifying target source code or workspace model files) with Header Controls, Overview Card, Guided Tour Bar, stacked Layer 2+ / Layer 1 SVGs, and Inspector Drawer.
5. **Present & Iterate**: Reports the output path, 3 key takeaways, honest caveats (any `unobserved` gaps, `llm_candidate`-only areas, or stale lock anchors), and follow-up drill-down options.

## 3. Installation & 3-Step Binary Resolution

From an extracted [{{ site.archsigVersion }} release bundle]({{ site.archsigReleaseUrl }}) (`$bundle`), copy or symlink **`skills/_shared/` alongside the `skills/archsig-*/` directories** into your AI coding agent's skills root:

- **OpenAI Codex**: `.codex/skills/` or `$CODEX_HOME/skills/`
- **Claude Code**: `.claude/skills/`
- **Generic agent workspaces**: any shared skills parent directory containing both `_shared/` and `archsig-*/` (including `agents/openai.yaml`).

### Automatic 3-Step CLI Resolution

Each execution SKILL resolves the `archsig` binary in strict order:

1. Explicit path or `$ARCHSIG_BIN`
2. Bundle-relative `"$skill/../../bin/archsig"` (`.exe` on Windows)
3. `$PATH` lookup via `command -v archsig`

It then runs `archsig version` to confirm `format: "archsig.response/1"` and `semantics: "archsig/0.6.0"`. If missing or incompatible in all three locations, the SKILL reports unverified and stops without compiling from source.

To smoke-test all 6 SKILL links, UC-1..UC-10 fixtures, and negative contracts (pure POSIX `sh`, no Python or `jq` required):

```sh
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

## 4. Prompting Pattern & Standard Workflow

Structure your initial request into **four explicit parts**, keeping the target repository (`--root`) separate from the writable ArchSig workspace (`$work`):

1. **Current implementation**: Target modules, operations, and files at a fixed revision.
2. **Preserved design rules (`invariant required`)**: Properties that must hold before and after change.
3. **Permitted edits (`change`)**: Fields that may vary (`allow`) and interfaces that must stay `fix`ed.
4. **Target goal**: Compliance check, minimal repair search, Pareto scope, multi-PR merge, visualization, or staged migration.

```text
Use $archsig-observe with repo=/path/to/repo (--root) and a separate writable workspace work=/tmp/archsig-work.
Preserve: forbid dependencies from Domain to Infra layers and keep module fan-out within each layer limit.
Allow: rerouting dependency edges (from stays fixed).
Record static-analyzer outputs via static_analysis, direct code readings via llm_candidate, and run verify / triage / solve.
```

### Scale & Freshness Discipline Built Into `skills/_shared/`

- **Incremental vs. bulk capture**: Single `archsig record` for small deltas; `archsig record --batch -` (JSONL) or generated `.archmap` + `fmt` + `lock` for 50–100+ subjects and static-analyzer exports.
- **Provenance separation**: Compiler/AST/linter outputs are recorded as `static_analysis`, direct LLM inspection as `llm_candidate` (conflicts preserved in `--candidate`), and confirmed specs as `specification via human_adopted`.
- **4-stage freshness recovery**: After code edits, SKILLs run `status --freshness` and `diff --impact`, relocate pure line shifts via `lock --relocate`, inspect every `stale_content` anchor individually (`record --extends` or targeted `lock --rehash --anchor "rel/path:L1-L2"`), and confirm via `diff v1 v2`.

## 5. Four Human Decision Gates (`HumanGate`)

Whenever computation or observation reaches a point requiring engineering or policy judgment, ArchSig emits a typed gate in `next_actions[]` (`action: "ask_human"`) and the SKILL pauses for human confirmation:

| Gate | Human Decision Required |
| --- | --- |
| `adopt_required_law` | Whether to promote an observed convention or optional hypothesis into an enforced `required invariant`. |
| `confirm_observation` | Which conflicting source reading or `llm_candidate` value reflects the actual code after inspecting cited lines. |
| `review_constraints_or_scope` | Which invariant, repair scope, bounded model-check bound, or compute limit to adjust on `refuted` or `undetermined`. |
| `choose_among_solutions` | Which candidate solution (`#0, #1, ...`), minimal edit scope, or next observation plan to adopt. |

## Where to Go Next

- [Quick Start (First 15 Minutes)](../quickstart/) — Verify your binary and run the billing invariant walkthrough
- [Architecture: Unified DSL & SHIGURE Engine](../architecture/) — Understand the three-layer architecture and 7 Law primitives
- [TLA+ Bridge](../docs/tla/) — Round-trip guarded state transitions with TLC via `archsig-observe`
- [Practical Use Cases](../docs/use-cases/) — Concrete playbooks across all 6 SKILLs
