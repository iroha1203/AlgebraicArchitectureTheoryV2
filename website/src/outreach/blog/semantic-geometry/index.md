---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Semantic Geometry of Architecture",
  "title": "Semantic Geometry of Architecture | iroha1203.dev",
  "description": "Does software architecture have a denotational semantics? Yes—meaning forms a geometric space. Lean-verified theorems, one-cent obstructions, and the reconstruction conjecture.",
  "dateStr": "2026-08-11",
  "tags": [
    "AAT",
    "Semantics",
    "Algebraic Geometry"
  ],
  "cover": "/assets/outreach/semantic_geometry_of_architecture_cover.jpg",
  "ogImage": "/assets/outreach/semantic_geometry_of_architecture_cover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 146,
  "relatedPapers": [
    "rising-sea"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/semantic-geometry-of-architecture"
}
---

## Summary

- Software architecture can be given a denotational semantics, differing from classical programming-language semantics in three respects: (1) syntax is generated from observation rather than hand-written, (2) the existence of global system meaning is itself a theorem, and (3) semantic breakage is treated as a measurable object rather than a fatal error.
- The foundational existence and structural theorems—global gluing, descent, torsor structure, and resolution invariance (the Atlas theorem)—are machine-verified in Lean 4 within **AAT (Algebraic Architecture Theory)**.
- Beyond existence lies a further question: what geometric structure does the space of meanings have? This article outlines **Semantic Geometry of Architecture** as a research program, illustrates the obstruction class on a concrete "one-cent drift" computation, states the Semantic Scheme Representability conjecture, and lays out the roadmap.

## 1. Starting from a whiteboard diagram

Design disagreements over competing processing paths often stall until someone draws a four-corner diagram on a whiteboard and asks whether the square is supposed to commute—that is, whether both paths must produce the same result. Once drawn, the places that must commute become equations to agree on, and the places allowed not to commute become explicit design trade-offs.

Programming languages formalize this relationship through **denotational semantics**, assigning mathematical meaning to syntactic programs. This article asks whether software architecture admits a corresponding theory and maps out the resulting research program: **Semantic Geometry of Architecture**.

## 2. The lineage of denotational semantics and the architectural gap

Denotational semantics developed by progressively enriching the mathematical structure of meaning:

1. **Sets and functions**: programs interpreted as input–output functions.
2. **Order and topology (Dana Scott)**: limits of approximations enabled a mathematical treatment of recursion.
3. **Categories (Lawvere's functorial semantics)**: theories as categories, models as functors, and semantic equations as commuting diagrams.
4. **Abstract model theory of specifications (Goguen and Burstall's Institutions)**: centered on the principle that "truth is invariant under change of notation."

Software architecture did not fit cleanly into this lineage because it lacks a fixed, parser-defined syntax. Inventing a syntax up front via architecture description languages (ADLs) or hand-written formal specs introduces double bookkeeping between description and implementation, and the two inevitably diverge in practice.

## 3. Generating syntax and semantics from observation (AAT)

**AAT (Algebraic Architecture Theory)** takes source code as the ground truth and generates syntax from observation rather than hand-written descriptions, with its mathematical core verified in Lean 4.

Typed facts extracted from code are called **Atoms** ("this module writes this state," "this operation emits this event," etc.). Combinations of Atoms generate the architectural syntax (a category of parts and a covering structure).

Specifications are written as equational **Laws**, and the semantic coefficients are generated from the same Atoms through those Laws. The denotation map is therefore a factorization of a single generative process out of Atoms rather than an external bridge between two unrelated worlds. From the coefficient generation contract to resolution invariance, Lean 4 theorems verify that no external input beyond Atoms and chosen Laws is required.

This design leads to three departures from classical denotational semantics.

### Turn 1: Syntax is observed, not written

Syntax arises from observing the implementation, and semantics stands on top of it. Semantics thus acts as a measuring instrument rather than a design-time document, eliminating double bookkeeping structurally.

### Turn 2: Global meaning is a theorem, not a given

In classical semantics, the denotation function is total and whole-program meaning exists by definition. In architecture, meaning is first defined locally over individual contexts (services, modules, aggregates) as **sections**. Choosing a **cover** of the system and gluing local meanings across overlaps to obtain a coherent **global section** (**descent**) is not automatic; its existence is a theorem.

Measuring overlap disagreements as an **obstruction class** yields the following equivalence over semantic coefficients (proved in Lean 4):

$$
\text{a global meaning exists} \iff \text{the obstruction class is } 0
$$

$$
\mathrm{Nonempty}\, P_{\mathrm{sem}}(W) \iff [r_{\mathrm{sem}}] = 0
$$

Here $P_{\mathrm{sem}}(W)$ is the space of global semantic states over cover $W$, and $[r_{\mathrm{sem}}]$ is the obstruction class. A parallel theorem holds for **repair**: given a family $s$ of local fixes (**lifts**) that restore Laws per component, the obstruction class

$$
\partial_U(s) \in \check{H}^1(U, \mathrm{ConDef})
$$

(where $\mathrm{ConDef}$ encodes repair directions) vanishes if and only if a global repair exists.

When global meaning exists, it need not be unique: the solution set forms a single orbit under the action of the group $H^0$ of globally coherent degrees of freedom (a **torsor structure**). Classical denotational semantics appears inside this picture as the degenerate case of a trivial cover where the obstruction always vanishes.

### Turn 3: Breakage is a measurement, not just an error

In architecture, non-commutativity—eventual consistency, concurrent operation ordering, or differing team interpretations—can be either a defect to fix or an intentional design decision. AAT treats breakage as first-class data: nonzero residuals are localized as cohomology classes on specific covers and overlaps.

Two further theorems in AAT complete the semantic picture:

- **Period Separation**: adding a measurement axis separates designs that previously looked identical—an architectural analogue of the full abstraction problem posed by Plotkin for PCF in 1977 and resolved via game semantics in the 1990s.
- **The Atlas Theorem**: changing reading granularity within the same axis leaves diagnostics invariant under explicit calibration conditions (with finite counterexamples showing false positives and hidden defects when the conditions fail). This serves as the well-definedness theorem of the semantics, turning the Institutions slogan into a theorem with explicit hypotheses and counterexamples.

Although global gluing, conormal descent, torsor structure, resolution invariance, and Period Separation were proved for distinct operational reasons, together they form a coherent denotational semantics.

## 4. The geometry of the space of meanings

Beyond existence ("does a global meaning exist?"), AAT asks what geometric shape the space of meanings has:

- **Failure carves out space**: failed Laws generate an obstruction ideal cutting out the lawful locus as a subspace.
- **Classification of breakage**: singularities and monodromy distinguish isolated gluing mistakes from system-wide twists.
- **Repair as deformation theory**: for an obstruction ideal $I$, the dual of $I/I^2$ ($\mathrm{ConDef}$) gives the tangent space of first-order deformations toward legality, making repair candidates a geometric object.
- **Evolution and dynamics**: design history reads as a family of spaces of meaning. If meanings form a moduli space, development and refactoring become trajectories in that space—connecting statics (shape of the space) and dynamics (motion of development).

## 5. Refutations and boundaries

In proving the Atlas theorem, an automated AI proof loop refuted its own target statement four times, and a no-go argument showed that shape-only conditions cannot suffice in principle, requiring a redesign of the coefficient layer. All four refutations remain in the Lean codebase as finite counterexamples.

The resulting bijectivity theorem in Lean reads:

```lean
theorem generatedComparisonH1Map_bijective [Fintype Source]
    (M : TargetSupportedNerveMorphism coarseReading fineReading hcoarser
      coarse fine)
    (laws : FiniteLawFamily Source)
    (hcoarse : laws.Adequate coarseReading)
    (hfine : laws.Adequate fineReading)
    (hC : M.ConditionC laws hcoarse hfine) :
    Function.Bijective
      (M.generatedComparisonH1Map laws hcoarse hfine)
```

Here `M` is the comparison morphism between coarse and fine readings, `laws` is a finite Law family, `hcoarse` and `hfine` express adequacy on both sides, and `hC` is calibration condition C shaped by the four refutations and the no-go.

A parallel effort to characterize the exact invariance boundary with finite syntactic conditions saw three generations of candidate definitions fall to counterexamples, yielding a negative result anchored in Lean: within an observation vocabulary seeing only adjacent parts, that boundary is indistinguishable in principle (promoting this to a full theorem is ongoing work). Recording these refutations clarifies the exact domain where the theory holds.

## 6. A concrete computation: the one-cent drift

To see that $H^1$ is a concrete calculation rather than a metaphor, consider the runnable "one-cent drift" example in the repository.

A pull request lands on a roughly 3,000-line Rust commerce service. Unit tests pass and every hunk of the diff looks reasonable locally, yet the PR charges the customer's card one cent more than checkout displays. For a basket subtotal of 33,990 cents and a 2.5% loyalty discount (exact discount 849.75 cents), three modules apply three different rounding conventions:

| Module | Convention | Discount |
| --- | --- | --- |
| Display (checkout) | round half-up on the total | 850 |
| Payment | per line, banker's rounding | 849 |
| Ledger (settlement) | never rounds | 849.75 |

Treating the three modules as three charts with three pairwise overlaps forming a ring gives the raw disagreements:

$$
r(\text{display} \to \text{payment}) = 849 - 850 = -1
$$

$$
r(\text{payment} \to \text{ledger}) = 849.75 - 849 = +0.75
$$

$$
r(\text{ledger} \to \text{display}) = 850 - 849.75 = +0.25
$$

A local repair shifts each chart $X$ by $c(X)$ within what its Law allows, changing disagreements by:

$$
r'(X \to Y) = r(X \to Y) + c(Y) - c(X)
$$

Display and payment can move only in integer cents ($c(\text{display}), c(\text{payment}) \in \mathbb{Z}$), while ledger must stay exact ($c(\text{ledger}) = 0$). No local repair can alter the fractional parts $+0.75$ and $+0.25$.

$H^1$ is the quotient of measured disagreements modulo disagreements producible by local repairs. Even minimizing via $c(\text{payment}) = 1$ leaves residual $(0, -0.25, +0.25)$: a quarter-cent mismatch persists as a nonzero global invariant. In the repository demo, a CI gate detects this class, blocks the PR, and passes once the rounding conventions are unified.

If the cover has only a single chart, there are no overlaps and the obstruction vanishes by definition (a cover degeneracy distinct from reading resolution in the Atlas theorem), recovering classical denotational semantics as a special case. The same mathematical skeleton—locally consistent observations admitting no global section—also underlies Abramsky and Brandenburger's sheaf-theoretic formulation of Bell's theorem in quantum mechanics.

## 7. Conjecture: Semantic Scheme Representability

As a long-term target, the program poses a representability conjecture. In algebraic geometry, $\operatorname{Spec} R$ turns a commutative ring $R$ into a geometric space. For an architecture $A$ and reading $r$, let $\mathrm{Sem}_{A,r}(R)$ be the collection of coherent realizations of meaning over coefficients $R$, generated from Atoms and Laws. The conjecture states that there exists a geometric object $M_{A,r}$ with a natural bijection:

$$
\mathrm{Sem}_{A,r}(R) \simeq \operatorname{Hom}(\operatorname{Spec} R,\, M_{A,r})
$$

If this holds, $A$ carries an intrinsic space of meanings $M_{A,r}$, unifying existence, degrees of freedom, and repair tangent spaces as properties of a single geometric object.

This follows Grothendieck's **functor of points** and the Yoneda lemma. Just as automorphisms of elliptic curves prevent a fine moduli scheme and motivate stacks, architectural realizations with automorphisms would lift the target from schemes to stacks.

The main hazard to guard against is circularity: $\mathrm{Sem}_{A,r}(R)$ must be defined independently as solutions of equations from Atoms and Laws rather than as maps into $M_{A,r}$. Failure modes are planned in advance: obstructions to scheme-level representability serve as evidence for ascending to stacks, and trivialization at the affine level triggers rebuilding the independent functor definition.

## 8. Name and positioning

The program is named **Semantic Geometry of Architecture**—the word order indicating geometry whose subject is the space of meaning, rather than geometry used merely as a tool for semantics. It is never abbreviated, to avoid colliding with Grothendieck's *Séminaire de Géométrie Algébrique* (SGA).

Its relationship to the surrounding components:

- **AAT (Algebraic Architecture Theory)**: pure mathematical foundation (statics of the space of meaning)
- **Semantic Geometry of Architecture**: research program built on AAT (this article)
- **SAGA theorems**: proved theorem series on gluing, repair, and descent
- **Atlas theorem**: proved theorem on resolution invariance (well-definedness)
- **SFT (Software Field Theory)**: dynamics on the space of meaning (development as trajectory)

## 9. Current status and roadmap

Already machine-verified in Lean 4: global gluing, conormal descent, torsor structure, the Atlas theorem, Period Separation, single-source generation completeness, and the core definitions (Atom-generated syntax, equational Laws, coefficient generation contract, denotation functor).

Open problems ahead: **base change of coefficients** (extending coefficient generation from $\mathbb{Q}$ to general coefficient algebras) as the first technical milestone, followed by moduli of meaning, Semantic Scheme Representability, 2-dimensional breakage (lax denotations), normal forms of the resolution hierarchy, and architectural full abstraction.

## 10. Closing

In practice, this framework yields a two-phase workflow: choose the equation system at design time (commuting diagrams and Laws), and measure residuals from observation after implementation. What happened on the whiteboard at the start of this article was a manual run of the first phase; AAT mechanizes the second phase as a measuring instrument.

## References

- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
- SAGA paper (Zenodo): [https://doi.org/10.5281/zenodo.21603761](https://doi.org/10.5281/zenodo.21603761)
- [The Atlas Theorem](../atlas-theorem/)
- [The SAGA Theorem](../saga-theorem/)
