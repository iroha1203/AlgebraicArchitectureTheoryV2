---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Atlas Theorem: How Far Can You Zoom Out?",
  "title": "Atlas Theorem: How Far Can You Zoom Out? | iroha1203.dev",
  "description": "Four refutations, 13,000 lines of Lean 4, and five days of AI proof loops leading to the Atlas Theorem: proving when software diagnostics stay invariant across code resolutions.",
  "dateStr": "2026-08-08",
  "tags": [
    "Lean 4",
    "AAT",
    "Atlas Theorem"
  ],
  "cover": "/assets/outreach/atlas_theorem_cover.jpg",
  "ogImage": "/assets/outreach/atlas_theorem_cover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 148,
  "subtitle": "Four refutations, 13,000 lines of Lean, and a proof that resolution doesn't change the diagnosis",
  "relatedPapers": [
    "rising-sea"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/atlas-theorem-how-far-can-you-zoom-out"
}
---

## Summary

- Experienced reviewers do not read every line of a codebase; they choose a reading resolution suited to the property under review. This article records a Lean 4 formalization of the conditions under which reading at a coarser resolution misses no architectural defects.
- **AAT (Algebraic Architecture Theory)** treats source code as the ground truth, abstracts observed facts as **Atoms**, encodes specifications as equational **Laws**, and detects gluing defects as cohomology classes $H^1$.
- The **Atlas theorem** proves that for two adequate readings—one a coarsening of the other—satisfying calibration condition C, their diagnostic $H^1$ classes are isomorphic: zooming out hides no defects, and zooming in creates no spurious ones. Violating the conditions produces both failure modes, backed by finite counterexamples.
- Over five working days (August 4–8, 2026), an automated AI proof loop refuted its own target statement four times, uncovered a no-go argument showing that shape-only conditions can never suffice, redesigned the coefficient layer, and completed the proof across 31 Lean modules (13,028 lines) passing a four-lane independent review.

## 1. Does resolution change the diagnosis?

A detailed portrait and a 16×16 pixel-art sprite can represent the same face; comics theorist Scott McCloud called this "amplification through simplification."

A parallel question arises in software architecture analysis: if you inspect a system at service granularity versus module granularity, do the same defects appear in the same places—not as a rule of thumb, but as a proved theorem?

This article documents the Lean 4 formalization of that result, the **Atlas theorem**, completed between August 4 and 8, 2026.

| Stage | Event | Artifact |
| --- | --- | --- |
| Refutation 1 | Missing face-lift condition | Condition C4 + finite counterexample (937 lines of Lean) |
| Refutation 2 | Unconstrained parallel edge lifts | Condition C5 + finite counterexample (622 lines) |
| Refutation 3 | Self-loop lifting to distinct endpoints | Condition C6 + finite counterexample (903 lines) |
| Pivot | **No-go**: shape-only clauses cannot suffice in principle | Coefficient generation contract (K0 / K1) |
| Refutation 4 | Spec hole in degenerate-face declaration | Hereditary declaration rule + finite counterexample (433 lines) |
| Completion | Claims (i)–(v) proved in 24 cycles | **31 modules / 13,028 lines** |

## 2. Background: granularity and the sampling analogy

The work lives in [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2), a Lean 4 formalization of AAT (Algebraic Architecture Theory). AAT observes source code as **Atoms**, models specifications as equational **Laws**, and analyzes architecture using algebraic geometry.

A longstanding gap in this framework was **granularity selection**. Every architectural analysis picks a resolution—services, modules, or methods. If the diagnosis varies with that choice, it is unclear whether a diagnostic reflects the architecture or the observer's chosen granularity.

Signal processing has a well-known analogue in the Nyquist–Shannon sampling theorem: sampling too coarsely relative to a signal's bandwidth creates spurious frequencies (aliasing) and erases real ones. Granularity selection is the corresponding sampling problem for architecture diagnostics.

### Glossary

| Term | Role |
| --- | --- |
| **reading** | Choice of resolution at which source code is partitioned into Atoms |
| **diagnostic class** | Algebraic invariant of a defect, computed from how parts glue together rather than inside individual files ($H^1$ cohomology class; $0$ means consistent, nonzero means a defect) |
| **adequate** | Expressibility of the target Law family at a given reading resolution |
| **comparison map** | Map connecting diagnostics of the fine reading and the coarse reading; bijectivity means resolution invariance |
| **witness** | Concrete finite data in Lean realizing an example or counterexample |

## 3. Statement and setup of the Atlas theorem

> **The Atlas Theorem** (Diagnostic Resolution Invariance Theorem)
> Given two adequate readings, one a coarsening of the other, satisfying calibration condition C, the comparison map is an isomorphism. Resolution choice does not alter the diagnosis: measuring finer adds no new diagnostics (No-New-Diagnostics corollary), and measuring coarser loses none.
> Conversely, coarsenings that violate the conditions genuinely produce spurious diagnostics or hide real ones, witnessed by finite counterexamples.

In Lean, this is structured as five claims: (i) construction of the comparison map, (ii) its bijectivity, (iii) the No-New-Diagnostics corollary, (iv) three counterexamples for broken conditions, and (v) a firing witness where all conditions hold simultaneously and a nonzero diagnostic class flows across the map.

### Nerves, readings, coefficients, and $H^1$

An architectural observation is represented as a finite combinatorial **nerve**: vertices are **charts** (each a part with its declared **support**), **edges** represent dependencies or overlaps between two charts, and **faces** (triangles) record checked consistency among three charts. The only nerve axiom is that each face's boundary triple aligns on matching endpoints: $e_0 : A \to B$, $e_1 : A \to C$, $e_2 : B \to C$ for some charts $A, B, C$.

Resolution is represented by a **reading**. When one reading coarsens another, a unique **factor map** $\pi$ sends fine values to coarse values (imported from an earlier theorem in the repository). The fine and coarse nerves are linked by a **nerve morphism** $\varphi$ commuting with endpoints and boundaries.

Coefficients are generated from a family of Laws. Descending each Law through a reading and applying the generation contract K0 / K1 (below) yields coefficient spaces on each cell and a three-term cochain complex:

$$
C^0\ (\text{charts}) \xrightarrow{\ d_0\ } C^1\ (\text{edges}) \xrightarrow{\ d_1\ } C^2\ (\text{faces})
$$

Here $d_0$ takes the difference of values at an edge's endpoints, and $d_1$ takes the alternating sum $e_0 - e_1 + e_2$ over a face's boundary. Because $d_1 \circ d_0 = 0$ follows as a theorem from face endpoint alignment, the first cohomology

$$
H^1 = \frac{\ker(d_1)}{\operatorname{im}(d_0)}
$$

is well-defined. Adjacent parts may be locally consistent while failing to reconcile around a loop; that irremovable mismatch survives in $H^1$.

From $\varphi$ and descent compatibility of coefficients, a cochain map induces the **comparison map** on $H^1$. Claim (ii) states that under condition C this map is bijective: surjectivity means coarsening hides no diagnostics, and injectivity means coarsening fabricates none.

| Theorem side | Perception analogy |
| --- | --- |
| Invariance theorem | Same face recognized across resolutions |
| Adequacy | Retaining the distinctions needed for the target property |
| False-positive counterexample | Pareidolia (seeing a pattern that is not there) |
| Hidden-defect counterexample | Detail lost at too low a resolution |
| Violating condition C | Moiré / aliasing |
| Law-relativity | Resolution sufficient for face recognition may not suffice for reading text |

Art historian Ernst Gombrich termed the viewer's contribution to interpreting an image "the beholder's share." In AAT, what stays invariant across resolutions is not raw code, but what the chosen Law family evaluates—hence invariance is Law-relative. Veteran engineers practice a similar informal switching during code review (interface granularity for API compatibility, line granularity for race conditions), but without a formal guarantee. Identifying calibration condition C—strong enough to guarantee invariance, yet not vacuous—was the core problem of the proof.

## 4. Refutation rounds 1–3

The proof ran in an autonomous AI agent loop. The human froze the requirements specification and adjudicated revisions; the agent kept iterating until it pinned either a proof or a counterexample in Lean. The first three rounds all produced refutations.

### Refutation 1: missing face lifts

Initial conditions C0–C3 constrained only charts and edges. The agent constructed a finite counterexample (937 lines of Lean) where a loop on the coarse nerve was filled by a face, while its lift to the fine nerve had only the boundary edges and no face. A defect vanishing on the coarse side survived on the fine side, breaking isomorphism. Condition C4 was added:

- **C4**: every coarse face has at least one fine face mapping to it under the nerve morphism.

### Refutation 2: parallel edge lifts

C0–C4 also fell (622 lines). A single coarse edge could lift to two parallel fine edges, creating a thin loop on the fine side with a diagnostic absent from the coarse side. Condition C5 was added:

- **C5**: at most one fine edge maps to each coarse edge (together with C2, exactly one).

### Refutation 3: displaced self-loops

C0–C5 was refuted next (903 lines). A coarse self-loop (an edge whose endpoints are the same chart) lifted uniquely to a fine edge connecting two distinct charts, causing a nonzero coarse diagnostic to vanish on the fine side. Whereas Refutations 1 and 2 broke surjectivity, this broke injectivity. Condition C6 was added:

- **C6**: every fine edge mapping to a coarse self-loop is itself a self-loop.

Although adding clauses one by one was not converging, pinning every refutation as a finite Lean counterexample meant none of the work was lost: these files later fed directly into claim (iv) of the theorem.

## 5. The pivot: a no-go on shape-only conditions

At this point the human halted the clause-adding loop and launched a separate search over candidate conditions with three explicit stopping outcomes:

- **A (success)**: find a condition excluding all three counterexamples with no new counterexamples in range.
- **B (structural negation)**: prove no such condition can exist in principle.
- **C (stall)**: no progress in either direction.

The outcome was **B**, established by a **two-point separation** argument found while designing the search. On a single fixed nerve incidence (the same charts, edges, and faces), varying only the coefficient data yields three distinct behaviors:

| Configuration | Comparison map |
| --- | --- |
| All coefficient dimensions equal to 1 | Isomorphism |
| Selected coefficients zeroed (support hole) | Not injective |
| Fine-side coefficients duplicated | Not surjective |

Every condition considered so far (C0–C6 and category-theoretic candidates) depended solely on nerve shape. Any shape-only predicate accepting the valid configuration must also accept the broken ones. In sampling terms, constraining the grid alone cannot prevent aliasing without constraining the signal's coefficients.

This no-go forced two structural changes: introducing a **coefficient generation contract (K0 / K1)** so coefficients are uniquely generated from Law evaluations, and relativizing geometric clauses of condition C to per-coordinate **subnerves**.

### Coefficient contract K0 / K1 and condition C

**K1 (derived supports)**: only charts declare supports. An edge's support is derived as the intersection of its endpoint charts' supports, and a face's support as the intersection of its three boundary edges' supports. Removing per-cell support freedom eliminates support holes.

**K0 (generated coefficients)**: the coefficient field is fixed to $\mathbb{Q}$. Each cell's coordinates are pairs $(\text{Law}, \text{value})$, where the values are the distinct values taken by the descended Law evaluation on the cell's derived support, each with multiplicity 1 (preventing duplication). The cochain spaces are:

$$
C^0 = \mathbb{Q}\text{-valued functions on } \{(\text{chart}, \text{Law}, \text{value})\}
$$

$$
C^1 = \mathbb{Q}\text{-valued functions on } \{(\text{edge}, \text{Law}, \text{value})\}
$$

$$
C^2 = \mathbb{Q}\text{-valued functions on } \{(\text{face}, \text{Law}, \text{value})\}
$$

Differentials $d_0$ and $d_1$ act coordinate-wise (identity on matching labels, $0$ on absent labels, no other correspondences). $d_1 \circ d_0 = 0$ follows per label from face endpoint alignment, and the comparison map's coefficient action is generated as the identity on $(\text{Law}, \text{value})$ from $\pi$-compatibility of descent.

**Coordinate subnerves and direct-sum decomposition**: for each coordinate $(\text{Law}, \text{value})$, the cells carrying that coordinate form a **coordinate subnerve**. Under K0 / K1, $H^1$ and the comparison map decompose as direct sums over coordinates, reducing each block to a 1-dimensional constant-coefficient comparison on its subnerve. Geometric clauses C1–C4 apply per coordinate subnerve; global clauses C0, C5, C6 apply to the full nerve.

Condition C in full:

- **C0 (cover-image agreement)**: each coarse chart's support equals the union of the $\pi$-images of the supports of fine charts in its fiber.
- **C1 (fiber connectivity)**: in each coordinate subnerve, each coarse chart's fiber graph (fine charts mapping to it and fine edges within the fiber) is nonempty and connected.
- **C2 (edge-lift existence)**: in each coordinate subnerve, every coarse edge has a lift in the subnerve.
- **C3 (local fiber acyclicity)**: in each coordinate subnerve, every rational 1-cycle on a fiber graph is a $\mathbb{Q}$-linear combination of boundaries of fine faces whose boundary edges all lie in the fiber (equivalent to vanishing first homology of the fiber).
- **C4 (coarse-face lift)**: in each coordinate subnerve, every coarse face has at least one fine face mapping to it (from Refutation 1).
- **C5 (unique coarse-edge lift)**: each coarse edge's $\varphi$-fiber has at most one element; with C2, exactly one (from Refutation 2).
- **C6 (self-loop endpoint reflection)**: every fine edge mapping to a coarse self-loop is itself a self-loop (from Refutation 3).

An explicit **anti-smuggling rule** is attached: C may not contain any clause equivalent (even one-directionally) to "the comparison map is an isomorphism" or "one side's $H^1$ vanishes." The single exception is C3, which inspects only individual fibers locally—analogous to Leray-type local acyclicity in classical Čech cohomology.

## 6. Refutation 4 and proof completion

Restarted on the revised specification, the loop found one more flaw (Refutation 4, 433 lines). A nerve morphism can mark fine edges and faces with no coarse image as unmapped (degenerate), but the rule allowed marking a face unmapped without requiring its three boundary edges to be marked unmapped—breaking claim (i) (constructibility of the comparison map). Adding a **hereditary** requirement closed the gap.

After that fix, the loop completed all five claims in 24 cycles.

### Five-stage proof architecture

1. **Block decomposition**: under K0 / K1, prove that complexes, $H^1$, and the comparison map split as direct sums over $(\text{Law}, \text{value})$, reducing each block to a 1-dimensional constant-coefficient comparison.
2. **Injectivity**: analyze the block kernel to show nonzero coarse classes survive on the fine side, using C6 to close the Refutation 3 path (with hereditarity supporting map constructibility).
3. **Surjectivity**: show every fine class lifts from a coarse class in four steps:
   - **Discrete Stokes theorem**: translate C3 into vanishing periods around fiber loops.
   - **Primitive construction**: build a potential on each fiber from vanishing periods.
   - **Descent**: express the normalized residue as a coarse 1-cochain via the unique-lift channel of C2 / C5.
   - **Cocycle verification**: use C4 face lifts to confirm the coarse 1-cochain is a cocycle.
4. **Main theorem and corollary**: assemble block bijections into the global bijection (claim (ii)) and derive No-New-Diagnostics (claim (iii)).
5. **Counterexamples and firing witness**: package the three counterexamples (false positive, hidden defect, broken condition C — claim (iv)) alongside a single firing witness where all conditions hold and a nonzero diagnostic class flows across the map (claim (v)), ensuring condition C is non-vacuous.

Every clause has a specific role: C3 kills local loops, C2 / C5 supply unique lifts, C4 transports face consistency, C6 and hereditarity prevent self-loop and degenerate-face failures, and C0 / C1 anchor the cover.

The final codebase spans **31 Lean modules and 13,028 lines**, depending only on standard axioms with zero `sorry`. It passed an independent 4-lane adversarial review (two math lanes, two Lean lanes; no major findings) and a separate completion audit.

## 7. Six operating rules for AI proof loops

Across the five days, humans handled only adjudication (freezing specs, approving revisions, setting stop conditions), while one agent ran the proof loop and separate agents ran adversarial review. Six rules made this reliable:

1. **Treat refutations as first-class outputs**: counterexamples were recorded in Lean and reused directly in the theorem package.
2. **State the crux up front**: declaring that identifying C was the substance of the theorem framed refutations as progress rather than failure.
3. **Freeze the specification**: no mid-loop goal edits; revisions require human adjudication and independent review.
4. **Pair every clause with a firing witness**: each new hypothesis must come with a non-vacuity requirement so the theorem cannot become hollow.
5. **Diagnose the language when patches stall**: after three rounds of adding clauses, switching to a structural no-go question exposed the missing coefficient contract.
6. **Multi-lane adversarial review**: independent math and Lean review lanes remove the incentive to declare premature completion.

## 8. Scope and limitations

- **Verification status**: machine-checked in Lean 4 with internal 4-lane review; external peer review (paper submission) is still ahead.
- **Finite models and sufficiency**: the theorem covers finite models over $\mathbb{Q}$. Condition C is sufficient; a general characterization of necessity remains open.
- **Diagnostic invariance, not raw observation invariance**: coarser readings do not preserve all raw data; invariance holds for the $H^1$ diagnostics evaluated by the declared Law family.

## 9. Why "Atlas" and what comes next

An atlas represents the same territory across multiple scales. AAT's mathematical text already used **chart atlas** for a covering family of charts, and the theorem directly establishes invariance under change of chart atlas—echoing the atlas-invariance of manifolds in differential geometry.

The planned next step is a **resolution sweep** on a real microservice system at service, module, and method granularities: verifying diagnostic stability in the adequate regime and observing false positives and hidden defects when adequacy is violated.

As AI agents generate code faster than humans can review line by line, knowing how coarsely a system can be reviewed without distorting diagnostics becomes a practical bottleneck. The Atlas theorem provides an initial formal foundation for that question.

## References

- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2) (theory, Lean proofs, counterexamples, and audit records)
- [The SAGA Theorem](../saga-theorem/)
