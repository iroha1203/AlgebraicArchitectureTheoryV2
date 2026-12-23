---
layout: research.njk
lang: en
navSection: vision
title: "Research Vision — AAT"
heading: "Software meaning forms a space."
eyebrow: "AAT RESEARCH // VISION"
abstract: "We study the space of software meanings defined by Atoms and Laws, formalize results in Lean 4, and implement finite computations in ArchSig."
description: "How SHIGURE connects the geometry of software realizations to formal proofs and reproducible computations."
order: 10
llmsLabel: "Research Vision (EN)"
---

> **Software meaning forms a space.**
> **We study its geometry and turn results with effective finite presentations into computations.**

We call this research program **Semantic Geometry of Architecture**. **Atoms** and **Laws** define a space of admissible realizations, the **moduli of meanings**. We study existence, obstructions, deformations, singularities, transport along readings, representability and finite determination.

## AAT / SHIGURE — Meaning Forms a Space

An Atom records a distinction in the vocabulary or a fact about a realization. Laws specify constraints on those realizations. When the inputs and definedness of equational Laws are fixed, their residuals cut out a common solution space.

Treating this locus as a geometric object turns recurring engineering failures into ordinary geometric calculations:

- **"Locally correct, globally broken"** becomes an obstruction to gluing local realizations along overlaps (descent).
- **Repairs** become deformations of the geometry relative to fixed substructures and admissible change scopes (**Ariadne**).
- **Impossibility of repair** is proved as a geometric obstruction rather than discovered only after failed iterations.

Following Grothendieck's *la mer qui monte* (the Rising Sea), instead of prying open each architectural failure case by case, we raise the mathematical water level until E2E failures, implicit interface assumptions, shared state, and cross-service drifts acquire exact coordinates.

## ArchSig — Computing with finite presentations

Our goal is to identify the data and hypotheses that turn a mathematical question into a finite computation on observations of real code.

**ArchSig** uses the Rust **SHIGURE engine**. Given the same Atom definitions, Laws, ArchMap, query and execution settings, it reproduces the same verdict with evidence and provenance.

- **Code reading** records AI interpretations as candidates (`llm_candidate`) and static analysis results as observations (`static_analysis`).
- **Deterministic computation** checks invariants, tests whether proposed changes can be combined, and searches for minimal repairs.

Missing observations can still leave a question settled. In a finite repair problem, every completion may admit the same unique repair, or every completion may rule out repair. When the available data or computation limits leave the question open, ArchSig reports `undetermined` and explains why.

## Lean 4 — Machine-Checked Proofs

All 7 parts of the SHIGURE monograph (Chapters 1–24 and Appendices A–E) are formalized in **Lean 4** with zero `sorry`, audited under standard axioms only. The kernel checks each formalized proof under the hypotheses stated in its theorem. [Lean 4 Verification Status](../aat/status/) summarizes coverage, source counts, axiom checks, and the chapter-by-chapter mapping of all 221 theorems.

## Where to Go Next

- Read the [SHIGURE Paper (arXiv:2612.22869)](https://arxiv.org/abs/2612.22869) and [Zenodo reproduction package](https://zenodo.org/records/25205222)
- Read the [SHIGURE Monograph](../aat/) (7 parts, 24 chapters, Appendices A–E)
- Inspect [Lean 4 Verification Status](../aat/status/)
- Try the [ArchSig v0.6.0 Engine](../archsig/)
