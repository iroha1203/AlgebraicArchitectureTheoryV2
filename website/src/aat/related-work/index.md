---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Related Work and Novelty — AAT"
heading: "Related Work and Novelty"
eyebrow: "AAT // POSITIONING & LITERATURE"
abstract: "How Algebraic Architecture Theory (SHIGURE) relates to institutions, sheaf semantics, contextuality, abstract interpretation, functorial data migration, bidirectional lenses, and Lawvere/sketch presentations."
description: "Positioning Algebraic Architecture Theory (AAT / SHIGURE) against algebraic specification, sheaf semantics, abstract interpretation, functorial data migration, lenses, and categorical sketches."
order: 147
llmsLabel: "AAT: Related Work and Novelty (EN)"
---

Algebraic Architecture Theory (AAT) is a mathematical theory that constructs relative architectures from **Atoms** and **Laws**, defines semantic objects and structure-preserving morphisms relative to readings and contexts, and develops their geometry, transport, comparison, obstruction theory, observation sufficiency, and local reconstruction. Below we compare objects, hypotheses, morphisms, and conclusions across six adjacent mathematical traditions to locate AAT's specific constructions and contributions.

## 1. Specification and Architecture Semantics

When a specification's vocabulary changes, its semantics must transform coherently. **Goguen and Burstall's institutions** ([GB92, §2.1, Def. 1](https://courses.grainger.illinois.edu/cs522/sp2016/InstitutionsAbstractModelTheory.pdf)) formulate this logic-independently via signatures, sentences, categories of models, and satisfaction relations, requiring sentence translation and model reduction along signature morphisms to preserve satisfaction; colimits of signatures induce colimits of theories ([GB92, Thm. 11, p. 108](https://courses.grainger.illinois.edu/cs522/sp2016/InstitutionsAbstractModelTheory.pdf)).

At the architectural connector level, **Allen and Garlan's Wright** ([AG97, §§8.1–8.2, Def. 8.1.2, Thm. 8.2.3](https://ix.cs.uoregon.edu/~michal/Classes/f01/fsv/papers/Allen-Garlan.pdf)) models component ports and connector roles/glue in CSP: if a connector is conservative and deadlock-free, and each attached port satisfies compatibility, the instantiated connector remains deadlock-free.

**AAT's contribution:** Starting from typed Atom vocabularies and positive-logic Laws ([Part I](../ch01-atoms-laws-theories/)), AAT passes to coefficient realizations ([Part II](../ch04-coefficient-realizations/)) and studies their geometry. For equational Laws whose inputs and definedness are fixed by the underlying structure, the residual ideal cuts out the locus of satisfying quantity assignments ([Chapter 5](../ch05-quantities-and-law-geometry/)). This turns architectural compatibility into an explicit relative geometry supporting semantics-preserving changes ([Part III](../ch07-semantic-changes-and-composition/)), relative repairs ([Chapter 11](../ch11-ariadne-relative-repairs/)), transport along readings ([Chapter 14](../ch14-transport-along-readings/)), and comparison of construction paths ([Chapter 15](../ch15-generated-comparisons/)).

## 2. Local Consistency and Cohomological Obstructions

Reading local behaviors as a single global system has precedents in **Goguen's sheaf semantics** ([Goguen92, §§2, 3.1–3.3, Prop. 26](https://ncatlab.org/nlab/files/Goguen-SheafSemantics.pdf)), where objects are sheaves, interactions are diagrams, and system behavior arises as a diagram limit under completeness, as well as in presheaf formulations of design views where pairwise agreement on shared parameters yields sheaf gluing ([Gibson26, Def. 3.2, Thm. 4.1](https://arxiv.org/html/2605.08609v1)).

The question of whether local assignments extend globally also appears in **contextuality**: **Abramsky and Brandenburger** ([AB11, §§2.2–2.5, Thm. 8.1](https://arxiv.org/pdf/1102.0264v7)) equate global extendability of empirical models with factorizable hidden-variable models, and **Abramsky, Mansfield, and Barbosa** ([AMB12, §4, Props. 4.2–4.3, §5](https://arxiv.org/pdf/1111.3620v2)) construct Čech obstruction classes by linearizing supports into free abelian groups—showing that non-vanishing obstructions certify non-extendability, while vanishing alone yields a linearized compatible family that may still fail to lift (as in the Hardy model).

**AAT's contribution:** AAT connects standard torsor trivialization ([Stacks, Tag 03AG](https://stacks.math.columbia.edu/tag/03AG)) directly to Law evaluation and relative repair spaces (**Ariadne**, [Chapter 11](../ch11-ariadne-relative-repairs/)), develops two-way descent along both declaration contexts and coefficient rings ([Chapter 10](../ch10-descent-of-realizations-and-changes/)), and analyzes deformation, intersection, mixed, and integer obstructions ([Chapter 12](../ch12-deformations-and-obstructions/), [Appendix C](../appendix-c-homological-constructions/)). Building on prior work **SAGA** ([SAGA, §§3.4–3.7, 4–5, Thms. 5.1–5.2](https://arxiv.org/html/2608.21458v1)), AAT further compares diagnostic families and designated obstructions across reading changes and cover refinements ([Chapter 16](../ch16-diagnostic-families/), [Appendix D](../appendix-d-finite-roots-and-stalks/)).

## 3. Abstraction and Information Preservation

What information must remain visible depends on the question being decided. **Cousot and Cousot's abstract interpretation** ([CC77, §§5–7, pp. 240–243](https://www.di.ens.fr/~cousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf)) connects concrete and abstract domains via order structures to guarantee sound fixpoint approximation; **Giacobazzi, Ranzato, and Scozzari** ([GRS00, §3, p. 372](https://www.sci.unich.it/~scozzari/paper/JACM00.pdf)) sharpen this by distinguishing completeness of abstract operations from fixpoint completeness.

**AAT's contribution:** [Part VI (Chapters 17–21)](../ch17-occurrence-identity/) characterizes inclusion-minimal observation sets sufficient for definite evaluation under missing data ([Chapter 18](../ch18-partial-presentations/)), invalidation cones and inclusion-minimal provenance supports under observation revision ([Chapter 19](../ch19-observation-revision/)), kernel criteria for observation sufficiency and local visibility ([Chapter 20](../ch20-observation-sufficiency/)), and constructible stratification, frozen-scope conservation laws, integer repair sufficiency, and Pareto trade-offs between admissible repair scopes and observation costs ([Chapter 21](../ch21-repair-and-observation/)).

## 4. Transport and Base Change

When schemas evolve, instances must migrate accordingly. **Spivak's functorial data migration** ([Spivak12, §§3.2, 3.4–3.5, 4, Props. 4.2.1, 4.3.1](https://arxiv.org/pdf/1009.1166v3)) models schemas as finitely presented categories, instances as set-valued functors, and migrations as restriction $\Delta$ together with its left and right adjoints $\Sigma, \Pi$. **Schultz, Spivak, Vasilakopoulou, and Wisnesky's algebraic databases** ([SSVW17, §§6–9](https://arxiv.org/pdf/1602.03501v3)) integrate types, operations, and equations inside a proarrow equipment. For comparing composite migrations via mates and Beck–Chevalley conditions, **Shulman's framed bicategories** ([Shulman08, §13, Def. 13.11](https://tac.mta.ca/tac/volumes/20/18/20-18.pdf)) and standard fibred category theory ([Stacks, Tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ)) provide the categorical backbone.

**AAT's contribution:** [Chapter 14](../ch14-transport-along-readings/) constructs transport simultaneously along theory interpretations, readings, and coefficient ring homomorphisms across copying, tensor, and locally free polynomial realizations, explicitly tracking $\mathrm{Tor}$ obstructions for partial domains. [Chapter 15](../ch15-generated-comparisons/) constructs comparison maps from adjunctions and studies their invertibility. Given an isomorphism $\alpha$ and an idempotent $d$ on its target, it shows that $d\alpha$ induces an isomorphism in the Karoubi envelope.

## 5. Lenses, Updates, and Comparison-Preserving Changes

In view-update theory, **Bancilhon and Spyratos** ([BS81, §§3, 5, 7, Thms. 5.6, 7.1](https://www.inf.unibz.it/franconispace/lib/exe/fetch.php?media=organisation%3Asakt%3A2013%3A5.pdf)) specify unexposed state as a *complement* and characterize unique constant-complement translators. **Foster et al.'s lenses** ([FGMPS04, §3.1, Defs. 3.1.2–3.1.3](https://www.cis.upenn.edu/~bcpierce/papers/newlenses-full.pdf)) axiomatize bidirectional `get`/`put` transformations, and **Johnson, Rosebrugh, and Wood** ([JRW12, §§3–4, Props. 3.1–3.2, 4.3](https://mta.ca/~rrosebru/articles/Lens2Cambridge.pdf)) relate lenses categorically to complements and split opfibrations.

**AAT's contribution:** AAT embeds total lenses and stateful protocols as concrete instances of semantic objects, studies the group extension over the subgroup of liftable visible changes and the obstruction to choosing lifts compatibly with composition ([Chapter 9](../ch09-quotients-symmetry-and-lifts/)), and shows how operational connectivity governs the degrees of freedom of hidden-state changes.

## 6. Presentations, Local Reconstruction, and Finite Determination

Functorial semantics begins with **Lawvere theories** ([Lawvere63, pp. 869–870](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/lawvere.pdf)) and **Barr–Wells sketches** ([BW85, Ch. 4, §1.2](https://tac.mta.ca/tac/reprints/articles/12/tr12.pdf)). **Berger, Melliès, and Weber's nerve theorem** ([BMW12, Thm. 1.10](https://math.univ-cotedazur.fr/~cberger/arities.pdf)) characterizes full faithfulness of nerves for monads with arities, while **Kelly's Cauchy completion** ([Kelly82, §5.8, Thm. 5.36](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kelly-book.pdf)) governs splitting of idempotents. Notably, the third edition of *Algebraic Databases* ([SSVW17, Appendix B.1–B.3](https://arxiv.org/pdf/1602.03501v3)) highlights the subtlety of distinguishing syntactic presentation morphisms from semantic morphisms.

**AAT's contribution:** [Part VII (Chapters 22–24)](../ch22-reconstruction-from-local-models/) proves equivalence between categories of realizations and categories of local tables by establishing full faithfulness and essential surjectivity directly from primitive local conditions ([Stacks, Tag 02C3](https://stacks.math.columbia.edu/tag/02C3)), reconstructs minimal linear realizations from finite Hankel tables ([Chapter 23](../ch23-finite-determination/)), establishes uniform word-length finiteness for total polynomial operations ([Chapter 24](../ch24-uniform-finiteness/)), and extends optimal migration paths to finite resource widths and time-indexed local cost composition ([Appendix E](../appendix-e-change-paths-and-costs/)).

## Summary: The Rising Sea Positioning

AAT offers a unified mathematical foundation (*Rising Sea*) in which realizations, semantics-preserving changes, relative repairs, cohomological and integer obstructions, observation sufficiency, and finite reconstruction all arise as instances of the same relative geometric constructions.
