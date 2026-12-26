---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "SHIGURE: Redesigning Software Engineering with Schemes and Stacks",
  "title": "SHIGURE: Redesigning Software Engineering with Schemes and Stacks | iroha1203.dev",
  "description": "Why moving architectural judgment from human intuition to computable geometry required schemes and algebraic stacks—and how SHIGURE transforms five everyday engineering workflows.",
  "dateStr": "2026-12-06",
  "tags": [
    "SHIGURE",
    "AAT",
    "Algebraic Geometry"
  ],
  "cover": "/assets/outreach/shigure_schemes_and_stacks_cover_1600x840.jpg",
  "ogImage": "/assets/outreach/shigure_schemes_and_stacks_cover_1600x840.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 128,
  "subtitle": "Why moving architectural judgment from human intuition to computable geometry required the core machinery of modern algebraic geometry.",
  "relatedPapers": [
    "shigure"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/shigure-redesigning-software-engineering-with-schemes-and-stacks"
}
---

For decades, software engineering has kept its hardest decisions inside engineers' heads: architecture design, code review, refactoring, and safe migration. Will this change break an invariant? Can multiple changes compose without conflict? Will this design survive the next small requirement shift? How much of the codebase do you actually need to read before you can say yes?

Now that AI writes code faster than humans can read it, that assumption is breaking down. What we are missing is not another linter or another test framework. **We need to move software change and architectural judgment onto a computable foundation—and redesign software engineering from the ground up.**

My research program, **Algebraic Architecture Theory (AAT)**, treats the source code as the single source of truth, stays independent of any programming language or framework, and formulates a single central question as pure mathematics: **what can we change while preserving what must stay true?** Recently, I rebuilt the entire mathematical foundation of AAT from scratch into a new unified framework called **SHIGURE**.

The defining difference between earlier AAT (the SAGA Theorem, the Atlas Theorem, and the *Rising Sea* foundational paper) and SHIGURE is straightforward: **SHIGURE introduces schemes and stacks—the central objects of modern algebraic geometry—not as loose metaphors, but as the actual mathematical foundation of the theory.**

"Why on earth would redesigning software engineering require schemes and algebraic stacks?"

That is a fair question. In this article, I skip the technical proof machinery and walk through the exact engineering walls that forced schemes and stacks into the picture. From there, we look at the broader landscape SHIGURE opens up, how five everyday engineering workflows change once the math connects to tooling, and the two major frontiers that remain: non-linearity and non-commutativity.

---

## 1. The Foundation of SHIGURE: Expressing What Must Stay True as Laws

AAT starts from two primitives: **Laws** and **Atoms**. In SHIGURE, **Law** sits at the very bottom of the theory.

- **Law (generalizing properties that must hold)**: An equation or formal condition capturing a property a software system must preserve. Laws are not limited to business rules or functional specifications (such as "reading after writing returns the written value" or "an internal transfer preserves the total"). **Architectural layer boundaries, design-pattern constraints, migration invariants, and structural coding rules—any property about the structure and semantics of code can be expressed uniformly as a Law.** (Runtime phenomena such as latency spikes or race conditions are explicitly outside this scope and remain the job of tests, profiling, and monitoring.)
- **Atom (minimal typed facts about structure)**: The minimal, typed structural facts observed from source code in order to state and evaluate Laws—what state types exist, what operations and relations exist, and how operations act on states—abstracted away from any specific language or framework.

In everyday development, the properties we care about are scattered across disconnected tools and vocabularies: specifications and tests for functional requirements, reviews and ADRs for architectural rules, linters for coding conventions. SHIGURE puts them into one language and works in a deliberate order: **choose the Laws you want to preserve, observe the corresponding Atoms from the source code, and generate the geometry from them.** Once they share a single foundation, questions like "which requirements does this architectural rule actually support?" or "what other implementations satisfy the same rules?" become part of one unified calculation.

---

## 2. What Earlier AAT Achieved—and the Three Walls It Hit

Earlier AAT already took Atom and Law a long way, yielding solid mathematical results by viewing local-versus-global consistency through geometry. The SAGA Theorem measured whether locally valid components glue into a coherent whole as a cohomological obstruction. The Atlas Theorem identified when coarsening a model preserves the diagnostic verdict for a chosen Law. Local reconstruction showed when a global structure can be recovered from local pieces. In short, **earlier AAT was a theory for measuring local-global mismatches and changes of viewpoint on a fixed design or fixed comparison target.**

Push further into real software engineering, however, and a fixed model hits three fundamental walls:

1. **We need the entire space of valid designs and changes, not just a yes/no check on one implementation.**
   In practice, knowing whether the current code satisfies a Law is only the start. What other implementations or repairs are possible while keeping a frozen boundary intact? How do changes compose with one another? Answering those questions requires treating the **entire space of solutions** as a first-class mathematical object.
2. **We need to distinguish current behavior from resilience to the next small change.**
   Two designs can pass the exact same test suite and exhibit identical observable behavior today, yet behave completely differently tomorrow: when a tiny new requirement arrives, one adapts with a small local tweak while the other forces a structural rewrite. A plain set of "points that satisfy today's spec" erases that difference in **flexibility and fragility**.
3. **We need to factor out arbitrary naming and representation choices without breaking gluing.**
   Renaming internal variables, swapping coordinate representations, or changing internal bases produces an isomorphic—essentially identical—design. Yet if you naively collapse isomorphic designs into a single point, you discard the record of *how* two components align across a shared interface, and global gluing breaks down.

These were not issues you could patch around locally. We needed a mathematical arena where structures themselves move, deform, and glue together while keeping their symmetries intact. That arena is built from **schemes** and **stacks**. And precisely because Law is expressive enough to span business specs, invariants, and architectural rules alike, the schemes and stacks built on top of it immediately come alive across every layer of software engineering.

---

## 3. Why Schemes?

A **scheme** is the foundational object of modern algebraic geometry, created by Alexander Grothendieck in the twentieth century. Despite the similar-sounding name, it has nothing to do with database schemas or URL schemes. In one sentence, a scheme is **a container for the space carved out by equations that keeps not just the set of solution points, but the full algebraic structure of the equations themselves.**

Most software engineers never encounter schemes in daily work, yet SHIGURE adopts them for three concrete, practical reasons.

![Three powers of a scheme: generating a solution space M from Laws, distinguishing smooth points from singular points, and gluing local charts into a global space.](../../../assets/outreach/shigure_schemes_and_stacks/scheme_three_powers_en.png)

### Power 1: Generating the Space of Valid Models Directly from Laws

SHIGURE begins by defining models—equipped with states, operations (including partial operations with explicit domains), relations, quantities, and Laws—along with structure- and observation-preserving morphisms between them. Crucially, those morphisms are not restricted to invertible isomorphisms; they include non-invertible transformations that forget auxiliary state or summarize details.

Once we introduce coefficients from a commutative ring, equational Laws become polynomial equations on parameters. From the "residuals" (the differences between the two sides of each Law), SHIGURE forms an ideal \(I\) and constructs the affine scheme \(\mathrm{Spec}(A/I)\) directly.

The key payoff is **representability**. The resulting space \(M\) is not a static catalog of one-off solutions. For any test context (any commutative ring \(R\)), the entire set of models satisfying the Laws over \(R\) corresponds one-to-one with maps \(\mathrm{Hom}(\mathrm{Spec}\,R, M)\). State the Laws, and the universal home for every realization satisfying them emerges automatically.

(There is a subtle trap when lifting plain set-level operations into algebraic rings: operations that reuse the same variable twice, such as Boolean AND, or discard inputs break naive linearization. SHIGURE solves this by grounding set realizations in coalgebras that preserve variable copying and discarding, proving that all original objects, morphisms, and Laws round-trip without losing meaning.)

### Power 2: Remembering Infinitesimal Change Directions, Not Just Static Points

If all you cared about were the set of solutions, plain sets or classical curves would suffice. The decisive reason to use schemes is that **they retain ideals and nilpotent directions rather than collapsing them away.**

Consider the equations \(t = 0\), \(t^2 = 0\), and \(t^3 = 0\). As plain sets of numbers, all three collapse to the exact same single point \(t = 0\). A scheme, by contrast, keeps the quotient ring \(A/I\) itself as the geometry of the space.

In software terms, this separates **"is this state valid today?"** from **"how does this design behave under a tiny first-order change?"** Introduce an infinitesimal perturbation \(\epsilon\) with \(\epsilon^2 = 0\) and test a small new requirement around the current implementation. Two designs whose current observable behavior is 100% identical can diverge dramatically: one absorbs the change through a small local adjustment (**a smooth point**), while the other cannot satisfy the first-order requirement no matter how you tweak it locally (**a singular point**).

"Works today, dead ends tomorrow"—a familiar form of technical debt—becomes a computable geometric distinction between smooth points, singularities, and deformation obstructions.

### Power 3: Gluing Local Charts When No Single Coordinate System Fits

Finally, real systems rarely fit inside one global coordinate system (a single affine chart).

When SHIGURE allows state carriers and operations themselves to vary, it first attaches named generators ("markings") and builds a local affine chart for each choice of basis. Even when no single basis covers the entire model globally, choosing different bases locally and gluing the overlapping charts along basis-change transitions produces one coherent global scheme.

---

## 4. Why Stacks, Too?

Schemes give us Law-generated solution spaces, infinitesimal change information, and glued local charts. Yet one critical piece is still missing—and that is where **stacks** (specifically algebraic stacks and quotient stacks, completely distinct from call stacks or tech stacks) enter the picture.

### The Symmetry Left Behind When You Remove the Name Tags

To build a scheme in the previous section, we relied on an artificial crutch: **name tags (markings / fixed bases)** specifying which generator is #1, which is #2, and so on. While those tags are pinned down, the only symmetry preserving them is the identity map, so a plain scheme works fine.

What we actually want, however, is a space of **design structures themselves (a moduli space)** that does not depend on arbitrary variable names or internal basis choices. The moment you peel off those name tags, **symmetries (automorphisms)**—transformations that map a design onto an equivalent version of itself—reappear.

### Collapsing Isomorphic Designs to One Point Breaks Gluing

It is tempting to say, "Isomorphic designs are the same, so just merge them into a single point (take a naive quotient set)." Do that, and gluing breaks.

Suppose components A and B each admit non-trivial internal symmetries (ways of permuting or transforming their internal representation without changing the design). If you throw away those symmetries by squashing each equivalence class into a bare point, then when you try to connect A and B across a shared interface to assemble the global system (descent), **the record of which orientation and alignment connects them has vanished.**

Even if every local piece looks valid, you cannot reconstruct the global design unless you retain the actual isomorphisms on overlaps and check that they agree consistently around triple overlaps.

### Quotient Stacks: Carrying Symmetry Instead of Erasing It

A **stack** solves this directly. Instead of storing a bare set of points, a stack carries a **groupoid** at every stage: both the objects *and* the isomorphisms (symmetries) between them. Rather than crushing equivalent designs into one featureless dot, a stack remembers *how* they are equivalent.

![Why stacks are needed: collapsing equivalent designs to one point erases alignment and breaks gluing, while a quotient stack keeps symmetries intact so parts glue cleanly.](../../../assets/outreach/shigure_schemes_and_stacks/stack_vs_quotient_en.png)

In SHIGURE, we start from the scheme of based realizations \(X_{\boldsymbol n}\) (a smooth atlas) and divide by the group of all basis changes \(G_{\boldsymbol n} = \prod_s \mathrm{GL}_{n_s}\) to form the **quotient stack**:

$$
\mathrm{Real}_{\boldsymbol n} \simeq [X_{\boldsymbol n} / G_{\boldsymbol n}]
$$

Forgetting the markings from the marked scheme yields a smooth surjection onto this stack, and gluing along local covers (effective descent along faithfully flat fppf covers) holds rigorously.

Putting everything together, SHIGURE's geometry takes shape as a clean **two-layer architecture**: the quotient stack of structures forms the base, and the space of quantities and Laws sits above it as a relative affine scheme (relative \(\mathrm{Spec}\)).

![Overall two-layer geometry of SHIGURE: marked and based schemes map into the quotient stack of structures, with the relative scheme of quantities and Laws sitting on top.](../../../assets/outreach/shigure_schemes_and_stacks/shigure_geometry_layers_en.png)

Here is how earlier AAT and SHIGURE compare side by side:

| Dimension | Earlier AAT (SAGA / Atlas / Rising Sea) | SHIGURE (New AAT Mathematical Framework) |
| --- | --- | --- |
| Primary arena | Diagnostics and comparisons on fixed models, covers, and readings | **Spaces where realizations and changes themselves move** (schemes & quotient stacks) |
| Role of Laws | Satisfaction checks and obstruction classes (e.g., Čech cohomology) | **Directly generate coordinate rings and schemes \(\mathrm{Spec}(A/I)\)** from residual ideals |
| Handling equivalence & symmetry | Fixed representations or equivalence classes | **Quotient stacks \([X/G]\)** that preserve automorphisms without fixing coordinates |
| Gluing (descent) | Primarily local data over structural covers | **Two-directional descent**: splitting declarations (contexts) × localizing coefficients (Zariski / fppf) |
| Reach of questions | Local-global consistency, resolution invariance, transport, reconstruction | All of the above, plus **spaces of changes, singularities & future requirements, observation sufficiency, and uniform finiteness** |

---

## 5. What Schemes and Stacks Unlocked Across SHIGURE

Placing schemes and stacks at the base unified software engineering problems that previously looked completely separate. Four pillars stand on top of that foundation:

### Pillar 1: The Full Space of Semantics-Preserving Changes
Not just states, but **semantics-preserving changes (morphisms) themselves** and their composition become geometric objects. Given a frozen part that cannot move, permitted transformation rules, and evaluation conditions, SHIGURE constructs the family of all admissible changes, completes partial diagrams, and classifies quotients, representative choices, and symmetry lifts in one framework.

### Pillar 2: Two-Directional Descent, Scoped Repair, and Deformation Obstructions
SHIGURE establishes **two-directional descent**—both along declaration splits (modules/specs) and along coefficient localizations—not only for objects, but for **non-invertible morphisms** as well.

On top of that sits **Ariadne**, a theory of relative repair: specify what is frozen and what is permitted to change, and the theory determines whether a repair exists, what obstruction blocks it, and what degrees of freedom remain afterward. Using the cotangent complex, SHIGURE analyzes smoothness and singularities—capturing **higher-order interference where every pair of changes is compatible yet all three fail together (triple obstructions)**, as well as the difference between designs that look identical today but diverge on future requirements. It also connects finite-fragment obstructions to global failure and characterizes when diagnostics faithfully reflect actual obstructions across changes of reading and coefficients.

### Pillar 3: Observation Theory and Minimal Required Information
One of SHIGURE's biggest expansions is a mathematical theory of **what—and how little—you need to observe to decide or repair a system**:

- **Identity and missing data**: Determines when identically named occurrences can be safely merged, separates incomplete knowledge into three values (*confirmed*, *refuted*, *undetermined*), and identifies the exact unobserved slots needed to settle a verdict.
- **Revision and multi-source integration**: Computes the invalidation cone when an earlier observation is corrected, and extracts the minimal supporting items when multiple sources (static analysis, tests, semantic reading) conflict.
- **Sufficiency and cost optimization**: Computes the minimal shared exposure needed to glue local solutions. For repair, it proves that **the information needed to decide whether a fix exists differs from the information needed to compute the concrete patch**—leading to a conservation law linking frozen scope and required observation, and simultaneous optimization of permitted change scope against observation cost.

### Pillar 4: Local Reconstruction and Finite Determination
From coherent local tables, SHIGURE reconstructs not just the underlying object, but all morphisms, constrained changes, and repairs. It then asks *when finite information suffices*: reconstructing minimal linear realizations from finite input-output tables (Hankel tables), proving uniform finite word lengths that test *every* operation sequence for total polynomial operations (along with where guarded operations break uniformity), and modeling multi-step migration paths with temporary resources and optimal transition costs.

### Where SHIGURE Stands Today — From Theory to Tooling

| Track | Status | Details |
| --- | --- | --- |
| **Mathematical Theory** | **Complete** | Self-contained pure mathematical text built from its own definitions and proofs (currently published in Japanese in the repository) |
| **Lean 4 Formalization** | **In Progress** | Machine-checked formalization and standard-axiom audits underway, currently centered on the core foundations: Laws, realizations, schemes, quotient stacks, and semantics-preserving changes |
| **Tooling (ArchSig)** | **Releasing Soon** | **ArchSig**, the deterministic engine connecting the theory to real codebases via finite computation, is nearing release. Engineers using it never need to compute schemes or stacks by hand |

*Note: The scope written in the mathematical text and the scope machine-checked in Lean 4 are tracked strictly separately.*

---

## 6. How Everyday Engineering Workflows Change

When SHIGURE's geometry—schemes, stacks, scoped repair, and observation theory—reaches everyday engineering through **ArchSig**, how do five routine workflows change?

![Five everyday engineering workflows transformed by SHIGURE: design, pull requests, code review, refactoring, and AI coding.](../../../assets/outreach/shigure_schemes_and_stacks/daily_engineering_workflow_en.png)

### 1. Architecture & Design

Traditionally, design means sketching one plausible structure that satisfies today's requirements, relying on experience and taste to guess whether it will stay extensible.

With SHIGURE, the Laws you want to preserve generate the **space of admissible designs**. Designs that behave identically today can be distinguished by whether they remain smooth under small future requirement shifts or sit at a singularity where local evolution dead-ends. Different internal representations or unit conventions across services (symmetries) no longer need to be forcibly flattened or hand-waved away—they can be glued together with verified alignment.

### 2. Pull Requests

Traditionally, a PR is a text diff merged once unit and integration tests pass. Catching subtle integration failures when individually green PRs combine still falls mostly on human intuition.

In SHIGURE, a PR is not just a line diff; it is a **structure-preserving morphism** checked against Laws and observations. Whether changes compose cleanly, whether frozen invariants hold, and even whether three individually compatible PRs trigger a higher-order conflict when combined become computable questions on the same geometry.

### 3. Code Review

As code volume grows, teams get pushed into a false binary: read every single line by hand, or stop reading and trust the test suite.

SHIGURE's observation theory breaks that binary. Without reading the entire codebase, you can separate **what is already settled by computation**, **what remains undetermined**, and **the minimal set of slots whose inspection decides the outcome**. When an assumption is revised, the invalidation cone pinpoints what must be rechecked; when static analysis, tests, and readings disagree, review narrows to the minimal conflicting evidence. Review shifts from exhaustive line-by-line checking to focused judgment on the points that actually matter.

### 4. Refactoring & Migration

Real-world refactoring often means editing first to see what breaks, watching blast radius creep outward, and improvising the order of multi-step migrations.

With SHIGURE's repair and migration-path theory, you declare **what stays frozen** and **what is permitted to change** up front. Computation then tells you whether a repair exists within that scope, what obstruction blocks it if not, and what design freedom remains afterward—including the trade-off between widening change scope versus gathering more observations, and safe multi-step migration paths that keep temporary overhead low.

### 5. AI Coding (Working with AI Agents)

AI coding brings its own failure modes: agents rapidly produce locally plausible code, drop architectural assumptions across sessions, generate parallel changes that collide at merge time, and still miss structural bugs even when stuffed with huge context windows.

On SHIGURE's geometry, instead of handing an agent an entire repository with vague instructions, you pass explicit **Laws, frozen boundaries, permitted change scopes, and required observation slots**. Multiple agent-generated candidates are filtered not by another round of gut-feel review—human or AI—but by deterministic computation verifying semantics preservation and compatibility. Agents generate fast, computation partitions guarantees and open questions, and humans focus on defining the promises and making the final calls.

---

## 7. Open Frontiers: Non-Linearity and Non-Commutativity

Introducing schemes and stacks moved AAT far beyond its earlier limits, yet completing SHIGURE has also brought the next two deep mathematical walls into sharp focus.

### Frontier 1: Strong Non-Linearity

SHIGURE already steps into non-linear territory with uniform finiteness for total polynomial operations and second- and third-order deformation obstructions. Even so, many of its sharpest general theorems—for concrete repair computation, observation sufficiency, and minimal realization—still center on linear, affine, or smooth regimes.

Real software is full of **strong non-linearity**: guarded conditional operations, state-dependent constraints, non-transverse intersections, and higher-order relations among redundant constraints. Indeed, SHIGURE itself exhibits examples where adding input guards breaks the uniform finiteness of polynomial operations. Classical schemes and first-order linearization inevitably lose information in that regime.

### Frontier 2: Non-Commutativity

Standard scheme theory is built on **commutative rings**, where multiplication order never matters (\(ab = ba\)).

In software, however, **order is fundamental**: state transitions, concurrency, event ordering in distributed systems, and non-commutative symmetries appear everywhere. SHIGURE already addresses non-commutative triple overlaps, where gluing cannot be reduced to abelian cohomology and conjugation plus higher coherence conditions remain explicit. Moreover, reasoning about "identifications between identifications of changes" pushes past what ordinary 1-stacks—which only track one level of isomorphisms—can represent cleanly.

### Directions Under Exploration: HTT and Derived Algebraic Geometry

To cross these two walls, I am currently exploring **Higher Topos Theory (HTT)** and **Derived Algebraic Geometry**:

- **Higher Topos Theory (HTT)**: Extends ordinary 1-stacks to \(\infty\)-categories and higher stacks that retain not only isomorphisms, but isomorphisms between isomorphisms to arbitrary depth—providing a natural home for non-commutative gluing and higher coherence conditions.
- **Derived Algebraic Geometry**: Replaces ordinary quotient rings \(A/I\) with derived rings, derived schemes, and derived stacks that preserve higher-order relations and non-linear intersection data from the start—unifying the higher obstructions and intersection corrections that SHIGURE currently handles piece by piece with truncated cotangent complexes and Tor.

Both directions are active research explorations—the next layer to build on top of SHIGURE.

---

## Closing

From earlier AAT, to schemes and stacks in SHIGURE, to HTT and derived algebraic geometry ahead—at first glance, it might look like a journey further away from day-to-day engineering.

The direction is the exact opposite. Schemes and stacks entered the picture to **liberate architecture design, PRs, code review, refactoring, and AI coding from intuition and exhaustive line-by-line reading**, moving them onto a computable foundation. When the mathematical water rises high enough, the theory disappears beneath the surface of tooling—leaving engineers with nothing but clear, grounded answers.

SHIGURE's mathematical text (currently published in Japanese), the ongoing Lean 4 formalization, and ArchSig are all being developed in the repository below. Feel free to explore:

- [Algebraic Architecture Theory / ArchSig Repository](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
