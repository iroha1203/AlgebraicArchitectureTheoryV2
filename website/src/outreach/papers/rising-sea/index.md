---
layout: paper.njk
lang: en
paperSlug: rising-sea
paperTitle: "Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction"
paperShortTitle: "Rising Sea Foundations Paper (arXiv:2609.27638)"
title: "Foundations of Algebraic Architecture Theory (Rising Sea) | iroha1203.dev"
description: "arXiv:2609.27638v1 & Zenodo DOI: 10.5281/zenodo.22913488. Foundational 285-page monograph developing AAT from Atoms and Laws to gluing, Čech obstruction, transport, and local reconstruction."
paperAbstract: "Develops the foundations of Algebraic Architecture Theory (AAT) from Atoms and Laws—covering gluing, Čech obstruction, diagnosis invariance (Atlas theorem), transport along exact changes, route comparison, encodings of lens and protocol semantics, and the main reconstruction theorem identifying full geometries with local models up to equivalence, with corresponding Lean 4 declarations listed in the appendix."
venueBadge: "arXiv · 2609.27638v1"
dateStr: "2026-09-23"
subjects: "cs.SE · cs.PL · 285 pages · CC BY 4.0"
arxivId: "2609.27638v1"
arxivUrl: "https://arxiv.org/abs/2609.27638v1"
zenodoDoi: "10.5281/zenodo.22913488"
zenodoUrl: "https://doi.org/10.5281/zenodo.22913488"
ogImage: "/assets/outreach/ogp-paper-rising-sea.png"
ogImageWidth: 1200
ogImageHeight: 630
katex: true
order: 12
bibtex: |
  @misc{nakahata2026risingsea,
    title={Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction},
    author={Nakahata, Hiroyuki},
    year={2026},
    month={sep},
    eprint={2609.27638},
    archivePrefix={arXiv},
    primaryClass={cs.SE},
    doi={10.5281/zenodo.22913488},
    url={https://arxiv.org/abs/2609.27638v1}
  }
---

## Abstract

AI-generated software changes make it increasingly important to determine what a change preserves, where local consistency fails to extend globally, and which alternatives remain. We develop the foundations of Algebraic Architecture Theory (AAT) from Atoms, typed primitive facts, and Laws, equations that objects must satisfy. A reading specifies what counts as structure and which operations and laws to preserve.

The main reconstruction theorem identifies the category of full geometries and all their structure-preserving morphisms with an independently defined category of local models, up to equivalence. Objects are recovered up to isomorphism and morphisms between fixed endpoints uniquely.

The theory addresses gluing, diagnosis, transport, classification of changes, and reconstruction. From finite Atom families we construct cores closed under operations and geometries with sites and coefficients. We give conditions under which a Čech obstruction detects the existence of a global state and, through comparison with repair semantics, a global repair. We compare diagnoses and give a finite criterion for uniform invariance given computable finite data. Transport along exact changes has a universal property and commutes with base change on exact pointed pullback squares. Comparisons of routes generated from the same square, finite comparison diagram, and geometry factor into an invertible comparison and an idempotent normalization. We characterize when observations determine comparison preservation and classify compatible lifts.

Encodings of lens and protocol semantics preserve and reflect laws and recover semantics-preserving morphisms. Applications classify and count operation-preserving changes and extend morphisms uniquely from finite tables. Corresponding Lean declarations are listed in the appendix.


## Table of Contents

- **Introduction**
- **Preliminaries and Notation**
- **Chapter 1.** Construction of Relative Architecture
- **Chapter 2.** Geometry of Laws and Local Consistency
- **Chapter 3.** Canonical Resolution and Diagnostic Invariance
- **Chapter 4.** Transport and Coherence of Composition
- **Chapter 5.** Base Change and Generated Comparisons
- **Chapter 6.** Idempotent Normalization and Realization
- **Chapter 7.** Comparison-Preserving Changes and Information
- **Chapter 8.** Presentation and Local Reconstruction
- **Related Work** / **Conclusions and Further Directions** / **References**
- **Appendix A.** Correspondence with the Lean Formalization
- **Appendix B.** Repository and Lean Build
- **Appendix C.** Disclosure of AI Use
