# Visual Patterns & HTML Guide for `archsig-visualize`

This reference defines layout patterns, deformation rules, data wiring, and visual conventions for generating high-clarity standalone HTML diagrams that pair **Layer 1 (Code Structure)** with **Layer 2+ (Architectural Geometry)**.

## 1. Page Architecture (Two-Layer Stacked Layout)

Use a clean, scannable layout where both layers are visible together without scrolling past walls of prose:

```text
+-------------------------------------------------------------------+
| Header: Title, Scope, Law Filter Pills, Layer Toggles, Legend     |
+-------------------------------------------------------------------+
| Guided Tour Bar: [Step 1] -> [Step 2] -> [Step 3]                 |
+-------------------------------------------------------------------+
| Overview / Summary Card (総評): 2-3 lines + key status bullets    |
+-----------------------------------------+-------------------------+
| Layer 2+ : Architectural Geometry (SVG) | Inspector Drawer        |
|   - Laws, boundaries, tiers, gates,     | - Plain explanation     |
|     invariants, tensions/violations     | - Real source snippet   |
| - - - - - Vertical Link Ribbon - - - -  |   (path:L1-L2)          |
| Layer 1  : Code Structure (SVG)         | - Counterpart layer btn |
|   - Class/type diagram, call flow,      | - [Collapsible] Law &   |
|     or module dependency graph          |   ArchMap raw details   |
+-----------------------------------------+-------------------------+
```

- When multiple geometric perspectives are requested (e.g., Tier Geometry + State Geometry, or Before vs. After diff), add a **Layer 3** panel or a layer switcher tab inside the upper area while keeping **Layer 1** anchored underneath.
- Include a compact link indicator (e.g., highlighted matching badges, color-coded connector pins, or a vertical "linked nodes" ribbon between Layer 2+ and Layer 1) so the eye immediately sees *which Layer 2+ concept maps to which Layer 1 code*.

## 2. Layer 2+ Geometric Metaphors (Deformation Toolkit)

Choose the metaphor that best makes the architecture click for an engineer—never force a raw mathematical graph when a cleaner spatial picture explains the design:

| User Lens | Layer 2+ Spatial Metaphor | What to Emphasize |
| --- | --- | --- |
| **Boundary & Layer Map** | Stacked strata, nested islands, thick boundary walls with narrow **gates** (`expose` / public entrypoints) | Dependency direction, forbidden cross-boundary arrows, what stays private |
| **Law-to-Code Tour** | Protected **zones** sealed by invariant locks/pillars, with callouts showing the enforcement mechanism | Where a Law is guaranteed (type, guard, constructor, middleware) vs. where it is merely assumed |
| **State / Data Flow Geometry** | Distinct state chambers connected by guarded bridges (`operation` / `when`), ownership badges (`Owned` / `Ref`) | Reachable transitions, blocked transitions, who owns mutation |
| **Tension / Change Impact Map** | Stable terrain vs. highlighted fault lines, cracked boundaries (`refuted`), and ripple rings (`diff --impact`) | Blast radius, fragile seams, why a change triggers a Law violation |

### Deformation Budget & Engineering-First Language

- **Engineering terms on stage, math/DSL backstage**: Canvas labels, legends, and tour captions must read like a senior engineer explaining the design on a whiteboard (e.g., `"保護されたドメイン層"`, `"Domain→Infra の禁止壁"`, `"依存先の上限"`). Place formal Law expressions, mathematical terminology (projection, invariant, fiber), raw Atom IDs, and formal status codes (`established`, `refuted`) in hover tooltips or a secondary/collapsible `"仕様・観測データ (Law / ArchMap)"` section in the Inspector Drawer.
- **Primary node count**: Aim for **5–15 nodes per layer**. If the workspace has 40+ Atoms, cluster them into meaningful conceptual blocks (e.g., `"Auth Middleware (6 items)"`) and show the full member list in the Inspector Drawer when clicked.
- **Edge discipline**: Show only structurally meaningful arrows on the main canvas. Collapse parallel edges between the same two clusters into a single labeled arrow with a count badge.
- **Click-to-traceability**: Make real source code (`path:L1-L2`) and backing observation records one click away from every node and edge.

## 3. Layer 1 Code Structure Patterns

Pick the Layer 1 representation that best grounds the chosen Layer 2+ lens:

- **Class / Type Diagram**: Boxes with struct/class/trait/interface name, key fields/methods relevant to the Law, and typed relationships (implements, owns, references).
- **Function Call Flow**: Left-to-right or top-to-bottom sequence of functions/handlers showing entrypoints, guard checks, and side-effect sinks.
- **Module / File Dependency Map**: Module containers grouping key symbols, showing import/call edges across files.

Keep Layer 1 focused on the code that actually participates in the story—omit unrelated utility files and note the scope boundary honestly.

## 4. Shared Embedded Data & Bidirectional Linking Schema

Embed all diagram metadata in a single `<script id="archsig-vis-data" type="application/json">` (or JS constant) inside the HTML so the UI is deterministic, inspectable, and zero-dependency:

```json
{
  "meta": {
    "title": "...",
    "scope": "...",
    "generatedFrom": ["archsig.workspace", "laws/core.law", "maps/v1.archmap"],
    "freshnessNote": "fresh | stale | cli_unavailable"
  },
  "laws": [
    { "id": "law-1", "name": "DomainNoInfraImport", "status": "established", "summary": "..." }
  ],
  "nodes": {
    "g-domain": {
      "layer": "Layer 2",
      "label": "Domain Core (Protected Zone)",
      "status": "established",
      "origin": "static_analysis",
      "groupedCount": 4,
      "laws": ["law-1"],
      "links": ["c-order", "c-pricing"],
      "explanation": "...",
      "atoms": ["DomainModule.order", "DomainModule.pricing"],
      "snippets": [
        { "path": "src/domain/order.rs", "lines": "12-28", "code": "..." }
      ]
    },
    "c-order": {
      "layer": "Layer 1",
      "label": "struct Order",
      "status": "established",
      "origin": "static_analysis",
      "laws": ["law-1"],
      "links": ["g-domain"],
      "explanation": "...",
      "atoms": ["DomainModule.order"],
      "snippets": [
        { "path": "src/domain/order.rs", "lines": "12-28", "code": "..." }
      ]
    }
  },
  "tour": [
    {
      "title": "1. The Protected Core",
      "caption": "...",
      "highlight": ["g-domain", "c-order", "c-pricing"]
    }
  ]
}
```

### Interaction Behavior

1. **Click a Layer 2+ node/edge**: Select it, highlight it + all IDs in `links` on Layer 1, dim unrelated nodes slightly, and populate the Inspector Drawer.
2. **Click a Layer 1 node/edge**: Select it, highlight it + all IDs in `links` on Layer 2+, dim unrelated nodes slightly, and populate the Inspector Drawer.
3. **Hover**: Soft preview highlight across both layers without replacing the locked selection in the Inspector Drawer.
4. **Law filter pill**: Highlight only Layer 2+ and Layer 1 nodes/edges belonging to that Law (plus an "All" reset).
5. **Tour step**: Highlight the step's `highlight` IDs across both layers and show the step's caption in the drawer or banner.

## 5. Provenance & Status Visual Vocabulary

Never blur verified facts, LLM interpretations, and unobserved gaps:

| State / Origin | Visual Treatment | Meaning |
| --- | --- | --- |
| **`established` / Verified** | Solid border, calm teal/green badge | Confirmed by ArchSig `verify` against observed facts |
| **`refuted` / Violation** | Bold crimson/amber border, dashed crack or alert badge | Violates a `required` Law |
| **`unobserved` / `missing`** | Dashed neutral gray border, hatched/muted fill, `?` badge | Not yet observed—**never** style as green/"OK" |
| **`llm_candidate` / Unconfirmed** | Dotted blue/indigo accent, `LLM` badge | Read from code by LLM, not yet mechanically confirmed |
| **`deformed` / Grouped Summary** | Stacked card effect or `×N` count pill | Multiple Atoms/symbols grouped for readability; click to inspect members |

## 6. Anti-Patterns to Avoid

- **Jargon-heavy canvas**: Flooding the main diagram with mathematical terms (`projection`, `fiber`, `invariant`) or raw DSL identifiers instead of everyday engineering language.
- **Layer 2-only abstraction**: Drawing boxes and arrows for Laws without a linked Layer 1 code structure diagram.
- **Unedited hairball**: Dumping every Atom and file into a tangled 80-node graph.
- **External dependencies**: Loading D3, Mermaid, Tailwind, or fonts from a CDN (breaks offline/local viewing).
- **Silent greenwashing**: Coloring unobserved modules green or hiding `stale_content` / `missing` status.
- **Invented code**: Paraphrasing or guessing source snippets instead of quoting real lines read from the repository.
- **Wall-of-text UI**: Putting long essays inside SVG nodes; keep canvas labels short and move explanations to the Inspector Drawer.
