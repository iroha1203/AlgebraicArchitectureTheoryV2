---
layout: paper.njk
lang: en
paperSlug: shigure
paperTitle: "SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry"
paperShortTitle: "SHIGURE Paper (arXiv:2612.22869)"
title: "SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry | iroha1203.dev"
description: "arXiv:2612.22869 & Zenodo DOI: 10.5281/zenodo.25205222. Formulates design, test design, verification, repair, and specification change in one geometric space using SHIGURE and ArchSig."
paperAbstract: "Formulates design, test design, verification, repair, and specification change in a single geometric space using SHIGURE (schemes and stacks for Algebraic Architecture Theory). Traces EIP-4895 withdrawal processing in Ethereum's Geth from diagnosis through re-verification with ArchSig, proves the (3ⁿ − 1)/2 Gwei minimum-total test-design theorem, and extends observation, composition, and higher-order deformation to rhythms, clocks, audio mixers, and linkages."
venueBadge: "arXiv · 2612.22869"
dateStr: "2026-12-20"
subjects: "cs.SE · Zenodo Artifact"
arxivId: "2612.22869"
arxivUrl: "https://arxiv.org/abs/2612.22869"
zenodoDoi: "10.5281/zenodo.25205222"
zenodoUrl: "https://zenodo.org/records/25205222"
ogImage: "/assets/outreach/ogp-paper-shigure.png"
ogImageWidth: 1200
ogImageHeight: 630
katex: true
order: 10
bibtex: |
  @misc{nakahata2026shigure,
    title={SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry},
    author={Nakahata, Hiroyuki},
    year={2026},
    month={dec},
    eprint={2612.22869},
    archivePrefix={arXiv},
    primaryClass={cs.SE},
    doi={10.5281/zenodo.25205222},
    url={https://arxiv.org/abs/2612.22869}
  }
---

## Abstract

In software development, design, test design, verification and repair, and specification change are often treated in separate frameworks, so analysis from an earlier stage fails to carry over to the next decision. We use **SHIGURE**, the edition of Algebraic Architecture Theory (AAT) that introduces schemes and stacks, to formulate structures, quantities, and permitted changes from a family of required rules (Laws) as a single geometric space. Contrasting observations with permitted edit operations on this space determines when a repair can be chosen without uniquely identifying the implementation candidate, and conversely enables both searching for test inputs sufficient to prescribe a repair and deciding whether an existing design can be retained under a specification change.

Using **ArchSig**, a Rust CLI implementing part of the theory, we trace EIP-4895 withdrawal processing in the Ethereum client Geth from diagnosis through re-verification. In a model where three credit sites spanning block generation and replay are toggled independently per item, when only the total balance increment on each path for one account is read once, we prove that the amount sequences that always identify the anomaly count coincide with those that prescribe a minimum-cost edit, with minimum total $(3^n - 1)/2$ Gwei for $n$ items. On a fault-injectable Geth test implementation, applying the selected edits makes outputs match the EIP-4895 introduction version across all tested cases. We further extend the conditions for observation, division of labor, composition, and higher-order deformation to rhythms, clocks, audio mixers, and linkages, clarifying the separation between fixed and adaptive tests and the obstructions that prevent first-order deformations from extending to second order.


## Table of Contents

- **Introduction** — A development cycle driven by one geometry, the vision of SHIGURE, experimental design, summary of main results, and roadmap
- **Preliminaries and Notation** — Sets, maps, observation fibers, rings, modules, dual numbers, terminology, and evidence categories

### Part I. One Geometry
- **Chapter 1.** Mathematical Foundations of SHIGURE
- **Chapter 2.** Computable Geometry — ArchSig

### Part II. One Subject, Diverse Questions
- **Chapter 3.** Diagnosis and Observation (Q1–Q3)
- **Chapter 4.** Ariadne — Repair and Design (Q4–Q5)
- **Chapter 5.** Division of Labor, Composition, and Evolution (Q6–Q9)
- **Chapter 6.** Designing Tests from Observation and Repair
- **Chapter 7.** Empirical Evaluation

### Part III. Beyond Subjects and Questions
- **Chapter 8.** Geometry of Observation and Identification
- **Chapter 9.** Geometry of Repair and Composition
- **Chapter 10.** Geometry of Deformation and Possibility

### Back Matter & Appendices
- **Related Work** / **Conclusions and Further Directions** / **References**
- **Appendix A.** Correspondence with the Lean Formalization and Verification Procedure
- **Appendix B.** Experimental Reproduction Procedures (ArchSig, Geth, and Cross-Domain Models)
- **Appendix C.** Additional Computational Examples (Magic, Music, and Exploratory Models)
- **Appendix D.** Disclosure of AI Use
