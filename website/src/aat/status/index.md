---
layout: research.njk
lang: en
navSection: status
monographLayout: false
katex: true
title: "Lean 4 Verification Status — AAT"
heading: "Lean 4 Verification Status"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "Lean 4 formalization status and chapter-by-chapter theorem index for all 7 parts of SHIGURE (Chapters 1–24, Appendices A–E; 221 results)."
description: "Lean 4 formalization status of the SHIGURE monograph: coverage across all 7 parts, source counts, axiom checks, and chapter-by-chapter mapping of all 221 theorems."
order: 148
llmsLabel: "Lean 4 Verification Status (EN)"
---

## Coverage by part

| Part | Chapters | Formalized theorems |
| --- | --- | --- |
| I · Laws and meaning | 1–3, Appendix A | [Models, interpretations and gluing](#part-i) |
| II · Families and Law geometry | 4–6, Appendix B | [Coefficient realizations, quantity models and moduli](#part-ii) |
| III · Semantics-preserving changes | 7–9 | [Changes, diagram completions and lifts](#part-iii) |
| IV · Local changes and repairs | 10–13, Appendix C | [Two-direction descent, Ariadne, obstructions and fragments](#part-iv) |
| V · Transport and diagnostics | 14–16, Appendix D | [Exact transport, normalization, diagnostics and spectral roots](#part-v) |
| VI · Observation | 17–21 | [Occurrence identity, partial presentations, revision, sufficiency and repair](#part-vi) |
| VII · Reconstruction | 22–24, Appendix E | [Local reconstruction, Hankel realizations, uniform finiteness and change paths](#part-vii) |

## Inventory and axiom checks

Counts cover `.lean` files under `Formal/SHIGURE/` at [revision {{ theoremIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ theoremIndex.revision }}/Formal/SHIGURE) (including auxiliary declarations).

{% include "lean-counts.njk" %}

- **Zero `sorry` placeholders.** The sole custom axiom is a [negative test]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxiomsTest.lean#L34) verifying that the audit rejects forbidden dependencies.
- The [axiom audit]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AxiomAudit.lean) ([audit command]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxioms.lean)) checks across all seven parts that transitive dependencies use only `propext`, `Classical.choice`, and `Quot.sound`.

## Theorem-to-Lean Index (All {{ theoremIndex.totalTheorems }} Results)

Each row links a numbered monograph result to its primary Lean 4 declaration in `Formal/SHIGURE/`.

{% include "lean-anchors.njk" %}
