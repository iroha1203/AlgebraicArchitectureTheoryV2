---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "The SAGA Comparison Theorem Preprint Is Out: Two Rulers, One Reading",
  "title": "The SAGA Comparison Theorem Preprint Is Out: Two Rulers, One Reading | iroha1203.dev",
  "description": "Two independent ways to measure \"locally correct, globally broken\" software agree: introducing the Lean-verified SAGA Comparison Theorem preprint on Zenodo.",
  "dateStr": "2026-07-27",
  "tags": [
    "Paper",
    "SAGA",
    "AAT"
  ],
  "cover": "/assets/outreach/SAGA_Two_Rulers_One_Reading.jpg",
  "ogImage": "/assets/outreach/SAGA_Two_Rulers_One_Reading.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 152,
  "relatedPapers": [
    "saga"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/two-rulers-one-reading"
}
---

## Summary

- We published a preprint on Zenodo ([DOI: 10.5281/zenodo.21603761](https://doi.org/10.5281/zenodo.21603761), CC BY 4.0) that formalizes "locally correct, globally broken" architectural failures mathematically, proves the central comparison theorem, and measures it on a real open-source system.
- The central result is a comparison theorem: **two independent measurements—one built in the language of repairs and one built in the language of equations, without either referencing the other—measure the exact same cohomology class $H^1$.**
- Under a gluing condition (the sheaf condition), **"the obstruction class is $0$" is equivalent to "a repair that glues the whole system exists."**
- The paper pins three layers—the mathematical proof, the Lean 4 verification status, and a reproducible measurement on a real microservice system—to a single immutable snapshot.

## 0. Background

This series develops software architecture as a mathematical object studied with definitions, theorems, counterexamples, and proofs, rather than only diagrams and heuristics. The key terms are:

| Name | Overview |
| --- | --- |
| **AAT (Algebraic Architecture Theory)** | An algebraic-geometric theory of software architecture. Typed minimal facts read from code (**Atoms**) are constrained by equations (**Laws**), modeling an architecture as the geometry of their solutions |
| **SAGA comparison theorem** | The paper's central theorem: obstructions measured in the language of repairs and obstructions measured in the language of equations coincide as the same cohomology class $H^1$ (named after Serre's GAGA; unrelated to the distributed-transaction Saga pattern) |
| **ArchSig** | A Rust measurement tool built on AAT that computes gluing obstructions deterministically from observation data and Laws |
| **Lean** | A theorem prover in which AAT's theorems are machine-checked |

[Two articles ago](../saga-theorem/) covered the proof of the theorem, and [the previous article](../saga-one-cent/) reported dogfooding it on an external open-source codebase. This article introduces the preprint that brings those results together.

## 1. No file has a bug, yet the system is broken

In the microservice benchmark [train-ticket](https://github.com/FudanSELab/train-ticket) (42 services), three services form a call triangle:

- **`order`** stores the order price as a raw string (`private String price`)
- **`inside-payment`** parses that string into `BigDecimal` for exact decimal arithmetic
- **`cancel`** parses the same string into a `double`, multiplies by 0.8, and rounds to two decimal places

Each service follows its own convention, and each pairwise handoff succeeds on its own terms. Following the refund computation around the loop, however, leaves an unaccounted remainder:

```text
original price:            12.33
cancel's convention:       0.8 × 12.33 = 9.864 → rounded → "9.86"
inside-payment's:          exact arithmetic → 9.864
remaining difference:      0.004 (less than one cent)
```

This sub-cent drift is not booked in any service's ledger, and no code in the repository reconciles all three services' amounts together. The paper calls this instance the **one-cent obstruction**.

The paper formalizes the mathematics that measures this phenomenon, proves the comparison theorem, verifies it in Lean 4, and reproduces the full diagnostic cycle on this example: obstruction measurement, CI gate block, pre-implementation verification of a repair plan, and gate pass.

## 2. Two independent ways of measuring

The core of the paper constructs two ways of measuring gluing failures from completely separate principles:

- **Ruler A (the language of repairs).** Each service (chart) has a set of permitted local repair moves—such as "unify the money reading to scale-2 `BigDecimal`" or "add explicit booking for the rounding remainder." Sequences of moves form *repair words*, and words with the same effect are identified to give each chart a space of distinct repair options. The obstruction measures **how neighboring charts' repair choices disagree around a loop without canceling out**.
- **Ruler B (the language of equations).** This construction does not reference repairs. Conventions (Laws) are written as a system of equations—such as "both charts determine the same currency value for the refund." The obstruction measures **the residue of equation violations surviving around the loop**.

Crucially, the two constructions are independent: no equations appear in Ruler A, and no repairs appear in Ruler B. Building two measurements on different principles gives no automatic guarantee that they agree.

**The SAGA comparison theorem** (Theorem 5.1 of the paper) proves that over a chosen finite cover, whenever a finite checklist of local compatibility conditions (listed explicitly in the paper) holds:

1. The coefficient scales used by the two rulers are naturally isomorphic.
2. That isomorphism identifies their cohomology classes in $H^1$: the obstruction class from Ruler A maps directly to the obstruction class from Ruler B.
3. If the family of repair states also satisfies the gluing condition (the sheaf condition), then **"the obstruction class is $0$" $\iff$ "a repair that glues the whole system exists."**

In short, semantic diagnosis (how to repair the system) and geometric computation (which equations fail) translate into each other in both directions.

## 3. Why this equivalence matters

Establishing that these two scales coincide provides three concrete benefits:

1. **A verified bridge between diagnosis and computation.** Repair language is what engineers and LLMs reason in ("unify these three services on scale-2 `BigDecimal`"), whereas equation language reduces to finite linear algebra and computes deterministically. ArchSig computes on the equation side, while users want answers on the repair side. The theorem proves that this translation is an exact isomorphism rather than an informal heuristic.
2. **Counterfactuals grounded in a theorem.** Tests cannot observe failures that did not occur, so "this fix prevented a global outage" has usually remained an informal claim. Part 3 of the theorem ($H^1 = 0 \iff$ existence of a global repair) lets a candidate repair be checked before implementation: if the obstruction vanishes, gluing is guaranteed by the theorem within the declared scope.
3. **Computable non-locality.** A nonzero obstruction class means no single chart can eliminate the discrepancy by changing only its own convention. Relabeling one service merely shifts the mismatch along adjacent edges while leaving the loop residue intact. Fixing it requires a structural change (such as explicitly booking the remainder), which the computation distinguishes from local drift.

## 4. Paper structure: three layers pinned to one snapshot

The paper presents the work in three layers, each answering a different kind of verification question:

- **Layer 1: Mathematics (Chapters 3–5).** The complete proof of the comparison theorem, from the two independent constructions through the coefficient isomorphism, $H^1$ isomorphism, obstruction correspondence, and global-repair equivalence.
- **Layer 2: Lean 4 (Chapter 6).** The main theorem bundle, intermediate lemmas, and concrete zero and nonzero witnesses are proved in Lean 4. Every row in the status table is `proved`, with zero `sorry` and only the three standard Lean/mathlib axioms, confirmed by a kernel-level axiom audit in CI.
- **Layer 3: Measurement (Chapter 7).** The end-to-end diagnostic run on the one-cent obstruction from Section 1:

| Stage | Result |
| --- | --- |
| Pre-repair measurement | `MEASURED_NONGLUING_RESIDUAL` — each chart obeys its own convention (`measured_zero`), yet the loop residue cannot be removed by per-chart baseline changes |
| Gate verdict | `BLOCKED_BY_GATE_POLICY` — stops the PR in CI |
| Measurement with repair plan (unified `BigDecimal` scale-2) | `REPAIR_GLUES_WITHIN_SELECTED_COMPLEX` |
| Before/after comparison | `MEASURED_OBSTRUCTION_NO_LONGER_RECORDED_AFTER_CHANGE` |
| Post-repair gate verdict | `PASS_WITHIN_GATE_POLICY` |

All three layers are pinned to a single snapshot via a *release identity* consisting of the Lean source tag, ArchSig version, and measurement input digests. Every claim in the paper can be traced to its status (proved, machine-checked, or measured) and its primary evidence.

## 5. What the paper does not claim

The paper fixes its scope boundaries explicitly in §5.7 and §7.5:

- **Cover-relative theorem**: The theorem holds over a chosen finite cover; no unconditional identification with cover-independent cohomology is claimed.
- **Explicit hypotheses**: The correspondence requires a finite checklist of conditions, and the appendix tracks which proof uses each condition. Finite counterexamples showing that dropping any condition breaks the isomorphism are also proved in Lean.
- **No claim of unassisted discovery**: Detecting the raw mismatch belongs to the lower observation stages. The SAGA stage connects local lawfulness, nonzero loop residue, and pre-verified repair gluing into one deterministic chain of verdicts.
- **No runtime frequency or monetary total**: Quantifying runtime impact is future work; unmeasured numbers are omitted.

## 6. Research outlook

The SAGA comparison theorem is the first local-to-global theorem in AAT to reach a complete proof. Chapter 9 outlines two next directions, kept explicitly separate from proved results:

- **Architecture schemes.** This paper addresses whether a single architecture glues. The next step treats an architecture itself as a geometric object—the vanishing locus (scheme) of its Law equations—and develops morphisms, base change, and fibers between architectures. That would give a geometric meaning to questions such as whether a refactoring preserves structure or exactly where a PR alters architectural shape.
- **SFT (Software Field Theory).** While AAT models static consistency at a point in time, SFT studies the dynamics of change, branching, and merging on top of that geometry. Treating version-control merges as descent of local changes leads to the target proposition that an architecture is modular if and only if its evolution satisfies descent, using SAGA's static comparison at each point in time.

## 7. Reading guide

For a first pass through the paper:

1. **Abstract and Chapters 1–2**: the problem statement and AAT framework.
2. **Chapter 7**: the one-cent measurement on train-ticket.
3. **Opening of §5.1**: a plain-prose summary of the comparison theorem, readable without the formulas.
4. **Chapter 9**: the research outlook, including the role of theorem-grounded deterministic checks in AI-assisted development.

## References

- Preprint (Zenodo): [SAGA: A Comparison Theorem for Local-to-Global Software Architecture](https://doi.org/10.5281/zenodo.21603761) (CC BY 4.0, PDF + reproduction bundle)
- [SAGA Paper Page](../../papers/saga/)
- [The SAGA Theorem Article](../saga-theorem/) / [train-ticket Dogfooding Report](../saga-one-cent/)
- [SHIGURE Monograph (Mathematical Text)](../../../aat/) / [ArchSig](../../../archsig/)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2) (MIT License; contains the Lean proofs, ArchSig, and measurement inputs)
- Target codebase: [FudanSELab/train-ticket](https://github.com/FudanSELab/train-ticket)
