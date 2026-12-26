---
layout: paper.njk
lang: en
paperSlug: saga
paperTitle: "SAGA: A Comparison Theorem for Local-to-Global Software Architecture"
paperShortTitle: "SAGA Paper (arXiv:2608.21458)"
title: "SAGA: A Comparison Theorem for Local-to-Global Software Architecture | iroha1203.dev"
description: "arXiv:2608.21458 & Zenodo DOI: 10.5281/zenodo.21603761. Proves that repair cohomology and equation-based Čech cohomology coincide in AAT, verified in Lean 4 and measured on train-ticket."
paperAbstract: "In a software architecture, each service can obey its own conventions and each handoff between adjacent services can hold, yet a semantic inconsistency can still remain across a full traversal. This paper independently constructs two cohomologies—one in the language of semantic repair and one in the language of equations—proves their isomorphism H^1_sem(U) ≅ H^1(U, Q_E) (the SAGA comparison theorem) in Lean 4, and demonstrates a reproducible diagnosis-to-repair cycle on the 42-microservice train-ticket benchmark."
venueBadge: "arXiv · 2608.21458"
dateStr: "2026-07-27"
subjects: "cs.SE · CC BY 4.0 · DOI: 10.5281/zenodo.21603761"
arxivId: "2608.21458"
arxivUrl: "https://arxiv.org/abs/2608.21458"
zenodoDoi: "10.5281/zenodo.21603761"
zenodoUrl: "https://doi.org/10.5281/zenodo.21603761"
ogImage: "/assets/outreach/ogp-paper-saga.png"
ogImageWidth: 1200
ogImageHeight: 630
katex: true
order: 14
bibtex: |
  @misc{nakahata2026saga,
    title={SAGA: A Comparison Theorem for Local-to-Global Software Architecture},
    author={Nakahata, Hiroyuki},
    year={2026},
    month={aug},
    eprint={2608.21458},
    archivePrefix={arXiv},
    primaryClass={cs.SE},
    doi={10.5281/zenodo.21603761},
    url={https://arxiv.org/abs/2608.21458}
  }
---

## Abstract

In a software architecture, each service can obey its own conventions and each handoff between adjacent services can hold, and yet a semantic inconsistency may remain that appears only on a full traversal of the system. This paper independently constructs two cohomologies measuring this gap between local and global correctness, and proves that they agree. The first construction speaks the language of **repair**: from the semantic repair options admitted in each local context and their equivalence relation, it generates the coefficient $M_{\mathrm{sem}}$. The second speaks the language of **equations**: it organizes the constraints of the architecture as a simultaneous equation system and generates the quotient coefficient $Q_E$ by its obstruction ideal. Over a selected finite cover $\mathcal{U}$ in Algebraic Architecture Theory (AAT), which constructs software architecture as algebraic geometry, and under finitely many selection conditions matching the local data, the comparison map induces the isomorphism

$$H^1_{\mathrm{sem}}(\mathcal{U}) \cong \check{H}^1(\mathcal{U}, Q_E)$$

together with a correspondence of residual classes. We call this the **SAGA comparison theorem**. The obstructions measured in the two languages are the same cohomology class, so semantic diagnosis and geometric computation translate into each other. Moreover, when the family of repair states satisfies the sheaf condition, a global repair exists if and only if the obstruction class vanishes on both sides.

The paper presents this result in three layers: the mathematical proof (Sections 3–5); the Lean formalization status at release time (Section 6); and a diagnosis in which the measurement tool ArchSig, on a real open-source microservice system, reproducibly walks the full circle from a measured nonzero obstruction to its disappearance after repair (Section 7). The three layers refer to the same release identity, and each claim is connected to primary evidence.


## Table of Contents

- **Section 1.** Introduction
- **Section 2.** The AAT Approach
- **Section 3.** AAT Foundations for SAGA
- **Section 4.** Semantic Repair and Equation-Generated Geometry
- **Section 5.** The SAGA Comparison Theorem
- **Section 6.** Lean Formalization Status
- **Section 7.** ArchSig: Executable SAGA Diagnosis
- **Section 8.** Related Work
- **Section 9.** Discussion and Research Outlook
- **Section 10.** Conclusion
- **Appendix A.** Attribution of Assumptions (Which Proof Consumes What)
- **Appendix B.** Lean Source Correspondence (Declarations, Labels, Source Files)
- **Appendix C.** Measurement Contract and Audit Surface of the ArchSig Case Study
