---
name: archsig-visualize
description: Scout an ArchSig 0.6.0 workspace (`.atoms`, `.law`, `.archmap`, verification results) and target source code, interview the user on what they want to see, and generate a standalone interactive HTML visualization that pairs Layer 1 code structure (class/type/call/module diagrams) with Layer 2+ architectural geometry (Law boundaries, tiers, invariants, flows, tensions). Use when an engineer wants to understand how a codebase implements its Laws and reduce cognitive debt through visual diagrams rather than reading every line.
compatibility: Requires sibling `../_shared/references/` directory and an existing ArchSig 0.6.0 workspace + target source tree. Optionally uses an `archsig` 0.6.0 binary (read-only commands only) to refresh verdicts or evidence. No external CDN or Python runtime required.
---

# ArchSig Visualize

Turn ArchSig observations (`.atoms`, `.law`, `.archmap`, verdicts) and real source code into a **single-file, interactive HTML diagram** designed for human comprehension and cognitive-debt reduction.

## 1. Core Design Principle: Always Pair Layer 1 (Code) and Layer 2+ (Geometry)

Every generated HTML **must** present at least two linked layers together—never abstract geometry alone and never raw code graphs alone:

| Layer | What It Shows | Purpose |
| --- | --- | --- |
| **Layer 2+ (Geometry & Laws)** | Deformed, intuition-first architectural geometry carved out by Laws: boundaries, tiers, gates, invariants, state spaces, tensions, and violations. Split into Layer 2 / Layer 3 when multiple abstraction levels or Law lenses help clarity. | Show *what properties are protected and what shape the design has* at a glance. |
| **Layer 1 (Code Structure)** | Familiar source-code structure: class/type diagrams, function call flows, or module dependency diagrams. | Anchor the picture in *concrete code engineers recognize*. |
| **Vertical Bidirectional Links (Mandatory)** | Selecting or hovering a Layer 2+ geometry element highlights the supporting Layer 1 classes/functions/edges and opens source snippets. Selecting or hovering a Layer 1 code element highlights the Layer 2+ geometry and Laws it participates in. | Bridge design intent and implementation so the reader achieves genuine "aha" understanding. |

## 2. Strict Read-Only Rule on Code & Model

- **Never modify** target source code, `*.atoms`, `*.law`, `*.archmap`, `archsig.workspace`, or `archsig.lock`.
- **Only run read-only `archsig` commands** (`version`, `status`, `verify`, `show`, `explain`, `diff`) if the CLI binary is available via the 3-step resolution in [Core Rules](../_shared/references/core-rules.md#1-binary-resolution-and-workspace-separation). Never build the binary from source if missing; if the CLI is absent, visualize directly from the workspace files and source code while marking verdicts as unexecuted/unverified.
- **Write only the output HTML file**, defaulting to `$ws/views/<topic-slug>.html` (outside the target source repo) or an explicit user-chosen path.

## 3. References to Load as Needed

- [Core Rules](../_shared/references/core-rules.md): Binary resolution, layer boundaries, 5 non-confusion rules (especially `Origin.mode`/`Origin.kind`, `missing != 0/ok`, and model != runtime proof)
- [Unified Inputs and DSL](../_shared/references/inputs-and-dsl.md): Reading `.atoms`, `.law` primitives, `.archmap` anchors, and `archsig.workspace`
- [Visual Patterns & HTML Guide](references/visual-patterns.md): Layer 1 + Layer 2+ layout recipes, geometric metaphors, deformation budget, provenance badges, bidirectional linking data schema, and anti-patterns

## 4. Visualization Workflow (5 Steps)

### Step 1: Scout First (Read-Only Recon)

Before asking the user anything, inspect the workspace and codebase so your questions are grounded in real findings:

1. Read `archsig.workspace`, `*.atoms`, `*.law`, and `*.archmap` (and recent `verify` / `diff` outputs if present, or run read-only `status --freshness` / `verify` when `cli` is available).
2. Read the key source files referenced by `@ "rel/path:L1-L2"` anchors to understand the actual classes, types, functions, and call paths.
3. Identify candidate highlights: active Laws, main architectural boundaries, violations/refuted items, `unobserved` (`missing`) gaps, or diff hotspots.
4. **If no ArchSig workspace exists yet**: inform the user clearly and recommend running [archsig-spec-check](../archsig-spec-check/SKILL.md) or [archsig-observe](../archsig-observe/SKILL.md) first (or ask if they want to stop here).

### Step 2: Interview the Human (Scout-Informed, 2–3 Questions)

Do **not** generate HTML blindly. Present a brief 3–5 bullet summary of what you found during Step 1 (Laws, key modules, notable findings), then ask **at most 3 concise questions** in the user's language (skip any question the user already answered):

1. **Scope (Where to look?)**: Whole system overview / a specific Law / a specific module or boundary / around violations or a recent diff?
2. **Layer 2+ Lens (What geometry to emphasize?)**:
   - **Boundary & Tier Map** (tiers, walls, gates, dependency direction)
   - **Law-to-Code Implementation Tour** (how a protected property is realized in code)
   - **State / Data Flow Geometry** (state spaces, guards, transitions, ownership)
   - **Tension / Change Impact Map** (violations, fragile seams, diff blast radius)
   - Or any free-form angle (e.g., "for onboarding", "just the seam between A and B")
3. **Layer 1 Code View (What code structure to show?)**: Class/type diagram / function call graph / module dependency diagram / let the agent pick the clearest fit.

### Step 3: Deform and Curate (Comprehension > Strictness, Zero Fabrication)

Follow [Visual Patterns & HTML Guide](references/visual-patterns.md) to edit raw observations into a picture an engineer can grasp in seconds:

- **Allowed & Encouraged Deformation**:
  - **Engineering-first vocabulary**: Use everyday engineering and domain language as the star of the canvas (titles, node labels, legends, tour steps, and plain-language explanations). Keep mathematical terms, raw DSL formulas, Atom IDs, and formal verdict labels (`established`, `refuted`, `static_analysis`) as **secondary details**—surfaced on hover tooltips or in a secondary/collapsible section of the Inspector Drawer.
  - **Cognitive budget**: Keep each layer's primary diagram to roughly **5–15 nodes**. Group minor Atoms, helpers, or boilerplate into named clusters and reveal their members on click.
  - **Spatial metaphors**: Arrange Layer 2+ purposefully—tiers as stacked strata, boundaries as walls/gates, invariants as locks/bridges, flows as directed rivers, violations as cracks/red alerts—rather than dumping an unreadable force-directed hairball.
  - **Narrative curation**: Add a 2–4 step guided tour ("How to read this diagram") that steps through the core insight across Layer 2+ and Layer 1.
- **Non-Negotiable Honesty & Traceability Rules**:
  - **Click-through to source & observations**: Clicking any element on Layer 2+ or Layer 1 must let the engineer immediately trace down to real source code snippets (`path:L1-L2`) and the backing ArchMap/Law observation records.
  - **Every Layer 2+ element must land on Layer 1**: Each geometric region, boundary, or edge must map to concrete Layer 1 code elements, real file paths + line numbers, and source Laws/Atoms.
  - **Never fabricate code or verdicts**: Quote only real code read from the repository.
  - **Distinguish fact, inference, and unknowns**: Visually distinguish verified checks, violations, LLM-inferred readings, unobserved gaps, and grouped summaries. **Never** render `unobserved`/`missing` areas as green/"OK" (Non-Confusion Rule #2).

### Step 4: Generate the Standalone HTML

Produce a **single self-contained `.html` file** (inline CSS, inline SVG, inline vanilla JS—zero external CDN dependencies so it opens reliably from local disk):

- Write all visible UI text, titles, node explanations, and tour steps in the **user's language**.
- Include these required components (details in [Visual Patterns & HTML Guide](references/visual-patterns.md)):
  1. **Header & Controls**: Title, scope summary, Law filter pills, layer visibility toggles (both layers visible together by default), and provenance legend.
  2. **Overview / Summary Card (総評)**: A compact, plain-language executive summary right above the diagrams (3–4 lines or 3 short bullets): overall architectural health, the single biggest takeaway or risk, and where to click first. When multiple snapshots/views exist, update the overview dynamically with the active view.
  3. **Guided Tour Bar**: 2–4 clickable narrative steps that highlight matching Layer 2+ and Layer 1 elements together.
  4. **Layer 2+ Panel (Geometry SVG)** and **Layer 1 Panel (Code Structure SVG)**: Stacked vertically (Layer 2+ above Layer 1) with visual link cues and full bidirectional hover/click highlighting driven by a shared JSON mapping embedded in the HTML.
  5. **Inspector Drawer (Side Panel)**: Shows the selected element's plain-language explanation ("why this exists / how the Law holds"), real source code snippets with `path:L1-L2` citations, counterpart layer jump links, and a secondary/collapsible section for formal Law expressions and ArchMap observation records.
- Save to `$ws/views/<topic-slug>.html` (create `$ws/views/` if needed) or the path requested by the user.

### Step 5: Present and Iterate

Report back concisely:

1. **Output path** to the generated HTML file.
2. **3 Key Takeaways** visible in the diagram (connecting Layer 2+ geometry to Layer 1 code).
3. **Honest Caveats**: Note any `unobserved` gaps, `llm_candidate`-only areas, or stale lock anchors seen during scouting.
4. **Iteration prompt**: Invite follow-ups such as drilling deeper into one Layer 1 module, switching the Layer 2+ lens to another Law, or adding a Layer 3 comparison view.
