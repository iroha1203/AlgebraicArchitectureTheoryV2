---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Algebraic Architecture Theory (AAT) — SHIGURE Monograph"
heading: "Algebraic Architecture Theory (AAT)"
eyebrow: "AAT // SHIGURE EDITION · ENGLISH"
abstract: "A 7-part, 24-chapter mathematical monograph (plus Appendices A–E) constructing the geometry of software realizations, semantics-preserving changes, relative repairs (Ariadne), observation sufficiency, and finite determination."
description: "Complete English edition of the SHIGURE monograph on Algebraic Architecture Theory: 7 parts, 24 chapters, Appendices A–E, Questions-to-Theorems index, and Lean 4 formal anchors."
order: 100
llmsLabel: "SHIGURE Monograph Overview (EN)"
sourcePath: "docs/aat/algebraic_geometric_theory/README.md"
---

Algebraic Architecture Theory (AAT) is a pure mathematical theory that specifies semantic objects and morphisms from **Atoms** and **Laws**, and investigates the entire space of their realizations, changes, and repairs. Starting from a common vocabulary that declares what distinctions are drawn, it constructs models carrying actual states, operations, relations, and quantities. From there, it develops the geometry determined by families of models, assembly from local data, obstructions to repairs and deformations, and the exact information required for judgment and reconstruction.

The two central questions of this monograph are:

> Given Laws, operations, and observations, what realizations and changes are possible?
> From the geometry of that entire space, how do we derive the existence and degrees of freedom of repairs, and the exact information required for judgment and reconstruction?

## Entry Points & Appendices

- [Introduction](introduction/): Overview of AAT, fundamental concepts and the ledger running example, the four guiding questions, and the seven-part roadmap.
- [Common Notation](notation/): Reference table and usage conventions for objects, morphisms, coefficients, and contexts.
- [Appendix A · Positive Logic Deduction and Soundness](appendix-a-positive-logic/): Deduction rules and soundness for the positive logic used in theory interpretations.
- [Appendix B · Coefficients, Affine Constructions, and Descent](appendix-b-coefficients-and-descent/): Base change of coefficients, affine constructions, and local-to-global assembly used in Part II.
- [Appendix C · Homological Constructions and Integer Obstructions](appendix-c-homological-constructions/): Cotangent complexes, regular sequences and formal smoothness, derived inverse limits, $\mathrm{Tor}$ and intersections, finite arithmetic criteria for integer repairs, harmonic regulators, Fitting ideals, and simple roots.
- [Appendix D · Finite Root Schemes, Diagnostic Dimension, and Descent](appendix-d-finite-roots-and-stalks/): Primitive realizations of diagnostic dimension, stalks at geometric points, and descent and selection of spectral root diagnostics.
- [Appendix E · Change Paths, Migration Width, and Costs](appendix-e-change-paths-and-costs/): Temporary migration resources, optimal words in finite graphs, time-indexed local cost composition, and reconstruction of all comparisons.
- [Related Work and Novelty](related-work/): Positioning of AAT relative to institutions, sheaf semantics, contextuality, abstract interpretation, functorial data migration, lenses, and sketches.
- [Lean 4 Verification Status](status/) and [Formal Anchors Audit](formal-anchors/): Coverage by part, selected Lean declarations and their axiom checks.

## Structure of the 7-Part Monograph

The argument across all 7 parts and 24 chapters proceeds from primitive declarations to the space of semantics-preserving changes, repairs and obstructions, observation and necessary information, and finally reconstruction and finite determination.

### Part I · Foundations of Laws and Meaning (Chapters 1–3, Appendix A)

Proofs are self-contained within Part I and Appendix A. It establishes Atom vocabularies, signatures, Laws, models and morphisms, restriction by declaration contexts, and local models.

1. [Chapter 1: Atoms, Laws, and Theories](ch01-atoms-laws-theories/)
2. [Chapter 2: Semantic Objects and Morphisms](ch02-models-and-morphisms/)
3. [Chapter 3: Contexts and Local Models](ch03-contexts-and-local-models/)

### Part II · Families of Realizations and Law Geometry (Chapters 4–6, Appendix B)

Building on Part I, Part II constructs presentations of realizations over coefficient rings, the relative geometry determined by quantities and Laws, moduli of families of models, and coefficient descent.

4. [Chapter 4: Coefficient Realizations and Semantic Recovery](ch04-coefficient-realizations/)
5. [Chapter 5: Relative Geometry from Quantities and Laws](ch05-quantities-and-law-geometry/)
6. [Chapter 6: Families of Structures and Moduli of Realizations](ch06-families-and-moduli/)

### Part III · Semantics-Preserving Changes (Chapters 7–9)

Constructs the space of semantics-preserving changes and constrained change families, and carries out quotients, symmetry analysis, choice of representatives, and classification of lifts.

7. [Chapter 7: Semantics-Preserving Changes and Composition](ch07-semantic-changes-and-composition/)
8. [Chapter 8: Constrained Changes and Diagram Completions](ch08-constrained-changes-and-completions/)
9. [Chapter 9: Quotients, Symmetry, and Classification of Lifts](ch09-quotients-symmetry-and-lifts/)

### Part IV · Local Changes, Repairs, and Obstructions (Chapters 10–13, Appendix C)

Develops two-way descent (along contexts and along coefficients), the space of repairs relative to fixed substructures and admissible scopes (**Ariadne**), deformation and intersection obstructions, and global recovery from finite fragments.

10. [Chapter 10: Descent of Realizations and Changes](ch10-descent-of-realizations-and-changes/)
11. [Chapter 11: Relative Repairs — Ariadne](ch11-ariadne-relative-repairs/)
12. [Chapter 12: Deformations, Singularities, and Obstructions](ch12-deformations-and-obstructions/)
13. [Chapter 13: From Finite Fragments to Globalization](ch13-fragments-and-globalization/)

### Part V · Transport, Comparison, and Diagnostics (Chapters 14–16, Appendix D)

Constructs transport along readings and coefficient morphisms, generated comparisons and normalization, and diagnostic families together with comparison of designated obstructions.

14. [Chapter 14: Transport along Readings and Coefficients](ch14-transport-along-readings/)
15. [Chapter 15: Generated Comparisons and Normalization](ch15-generated-comparisons/)
16. [Chapter 16: Diagnostic Families and Obstruction Comparison](ch16-diagnostic-families/)

### Part VI · Observation and Necessary Information (Chapters 17–21)

Proceeds from primitive occurrence identity and observation vocabularies to completion and definite evaluation of partial presentations, observation revision, invalidation cones, and multi-source integration. From structural constraints, it determines minimal auxiliary attributes, required unobserved slots, and verification targets. For completed candidate families, it studies observation sufficiency for judgment, numerical correction, and solution selection, minimal public completions, integer free/torsion obstructions, overwrite substitutions, and joint optimization of repair scopes and observation costs.

17. [Chapter 17: Occurrence Identity and Observation Vocabulary](ch17-occurrence-identity/)
18. [Chapter 18: Partial Presentations, Missing Data, and Open Domains](ch18-partial-presentations/)
19. [Chapter 19: Observation Revision, Invalidation, and Multi-Source Integration](ch19-observation-revision/)
20. [Chapter 20: Observation Sufficiency and Selection](ch20-observation-sufficiency/)
21. [Chapter 21: Repair and Observation](ch21-repair-and-observation/)

### Part VII · Reconstruction and Finite Determination (Chapters 22–24, Appendix E)

Reconstructs objects, all morphisms, constrained changes, and the entire space of repairs from primitive local tables. Establishes finite determination and effective recovery, reconstruction of minimal linear realizations from finite Hankel tables, and uniform word lengths sufficient for deciding all words of total polynomial operations. Appendix E extends this to finite migrations and optimal change-path reconstruction.

22. [Chapter 22: Reconstruction from Local Models](ch22-reconstruction-from-local-models/)
23. [Chapter 23: Finite Determination and Minimal Realizations](ch23-finite-determination/)
24. [Chapter 24: Uniform Finiteness of Polynomial Operations](ch24-uniform-finiteness/)

## From Questions to Theorems

| Question | Main Constructions and Theorems |
| --- | --- |
| How far should occurrences of the same name be identified, and what must be separated as attributes? | [Minimal functional closure](ch17-occurrence-identity/#171-primitive-occurrences-and-functional-identification), [use contexts (Ch. 17)](ch17-occurrence-identity/#172-usage-contexts-and-sound-quotients), [Minimal codomain of auxiliary attributes (Ch. 17)](ch17-occurrence-identity/#173-minimal-value-ranges-of-auxiliary-attributes) |
| From missing data or open carriers, what is already settled and what must be read next? | [Completions and supervaluation / three-valued evaluation (Ch. 18)](ch18-partial-presentations/#182-supervaluation-and-three-valued-evaluation), [Solution quantification and required slots (Ch. 18)](ch18-partial-presentations/#183-quantification-of-solutions-and-required-slots), [Open carrier domains and local exhaustion (Ch. 18)](ch18-partial-presentations/#184-open-carrier-domains-and-local-exhaustiveness) |
| After revising an observation, what remains valid and where should multi-source records be verified? | [Invalidation cones and projection invariance (Ch. 19)](ch19-observation-revision/#192-invalidation-cones-from-structural-constraints), [Multi-source presentations and higher structural conflicts (Ch. 19)](ch19-observation-revision/#194-multi-source-presentations-and-higher-order-structural-conflicts), [Minimal provenance support (Ch. 19)](ch19-observation-revision/#195-minimal-items-sustaining-a-conclusion-after-verification) |
| Can a designated correction or the entire repair space be lifted back from a comparison target? | [Lifting designated corrections, all solutions, and residuals (Ch. 16)](ch16-diagnostic-families/#167-lifting-a-designated-correction-directly), [Primitive comparisons and fibers of designated repairs (Ch. 11)](ch11-ariadne-relative-repairs/#1110-comparison-of-primitive-operations-and-fibers-of-designated-repairs) |
| How do diagnostics behave under presentation changes and local gluing? | [Support-compatible presentation changes](ch16-diagnostic-families/#168-support-compatible-changes-of-presentation), [actual intersections of the selected cell sets (Ch. 16)](ch16-diagnostic-families/#169-gluing-two-regions-via-actual-cell-intersections), [Safety over full Law families and finite observation width (Ch. 20)](ch20-observation-sufficiency/#206-safety-for-all-law-families-and-finite-width-observations) |
| How does the information required for repair vary with structure and scope? | [Constructible stratification of required information (Ch. 21)](ch21-repair-and-observation/#216-structural-parameters-and-stratification-of-necessary-information), [Three-term conservation law for frozen scopes (Ch. 21)](ch21-repair-and-observation/#219-frozen-scopes-and-the-three-term-conservation-law) |
| What do undefined states, coefficient base changes, and Law deformations change? | [Quotients of unary partial operations and preserved sections (Ch. 9)](ch09-quotients-symmetry-and-lifts/#96-quotients-and-preserving-sections-for-unary-partial-operations), [Linear domain intersections and $\mathrm{Tor}$ (Ch. 14)](ch14-transport-along-readings/#146-intersections-and-value-maps-of-linear-domains), [Law-generated conormal coefficients and first-order lifts (Ch. 12)](ch12-deformations-and-obstructions/#127-law-generated-conormal-coefficients-and-first-order-lifting-of-designated-sections) |
| Can realizations and moduli be constructed from finite published words? | [Minimal realizations from finite Hankel tables (Ch. 23)](ch23-finite-determination/#234-minimal-realizations-from-finite-hankel-tables), [Intrinsic generators and Grassmann presentations (Ch. 6)](ch06-families-and-moduli/#66-intrinsic-generators-from-input-words-and-minimal-realizations) |
| How are integer obstructions and diagnostics over realization families read? | [Integer obstructions, finite prime powers, and designated comparisons (Ch. 16)](ch16-diagnostic-families/#1612-integer-obstructions-finite-prime-powers-and-designated-comparisons), [Geometry realizing diagnostic dimension (Ch. 16)](ch16-diagnostic-families/#1611-geometry-realizing-diagnostic-dimensions), [Spectral root diagnostics and selection on quotients (Ch. 16)](ch16-diagnostic-families/#1613-eigenvalue-root-diagnostics-and-selection-on-quotients) |
| Can multiple changes or subsequent requirements be realized simultaneously? | [Mixed and triple obstructions (Ch. 12)](ch12-deformations-and-obstructions/#128-mixed-obstructions-of-two-changes-and-triple-lifting), [Lifting designated requirements and smooth open loci (Ch. 12)](ch12-deformations-and-obstructions/#1210-lifting-specified-requirements-and-smooth-open-sets) |
| Can partial observation alone certify impossibility or guarantee external substitution? | [Closed subpresentations and shared declarations (Ch. 11)](ch11-ariadne-relative-repairs/#1112-impossibility-witnesses-from-partial-observation-and-environment-independent-replacement), [Weighted observation queries on finite candidates (Ch. 21)](ch21-repair-and-observation/#2110-weighted-observation-of-finite-candidates) |
| What must be published to evaluate admissible changes locally and glue solutions from shared values? | [Kernel criterion for local visibility (Ch. 20)](ch20-observation-sufficiency/#209-local-visibility-across-all-admissible-changes), [Shared value matching and minimal public completion (Ch. 20)](ch20-observation-sufficiency/#2010-publicly-shared-values-and-gluing-of-solutions) |
| How do the observations needed for integer repairs and overwrite substitutions differ? | [Two kernel conditions for integer affine repairs (Ch. 21)](ch21-repair-and-observation/#2111-observation-sufficiency-for-integer-affine-repairs), [Effective input matrices after overwrite substitution (Ch. 21)](ch21-repair-and-observation/#2113-translation-corrections-and-concrete-overwrite-replacements), [Pareto optimization of admissible scopes and observation cost (Ch. 21)](ch21-repair-and-observation/#2114-joint-optimization-of-admissible-scope-and-observation-cost) |
| Can all words of total polynomial operations be decided within a finite uniform bound? | [Maximal safe state schemes and base change (Ch. 24)](ch24-uniform-finiteness/#244-maximal-safe-state-scheme-and-coefficient-change), [Universal coefficients and terminating uniform word-length algorithm (Ch. 24)](ch24-uniform-finiteness/#243-universal-coefficients-and-computable-uniform-word-length) |
| With what width and temporary resources can a migration run, and how are optimal paths recovered? | [Migration width, simultaneous Law changes, and temporary resources (Appendix E)](appendix-e-change-paths-and-costs/#e2-laws-simultaneous-change-width-and-temporary-resources), [Time-indexed local composition and optimal-path groupoid (Appendix E)](appendix-e-change-paths-and-costs/#e4-time-indexed-local-composition-and-all-minimal-solutions) |

## Foundations and references

The monograph builds on the foundational conventions in [Common Notation](notation/) and states the hypotheses used in each result. For the published SHIGURE paper connecting the theory with ArchSig and empirical evaluations, see [arXiv:2612.22869](https://arxiv.org/abs/2612.22869) and the [Zenodo reproduction package](https://zenodo.org/records/25205222). For comparisons with earlier work, Lean coverage and individual declarations, see [Related Work](related-work/), [Lean 4 Status](status/), and [Formal Anchors Audit](formal-anchors/).
