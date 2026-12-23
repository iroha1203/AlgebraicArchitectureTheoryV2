---
layout: research.njk
lang: en
navSection: status
monographLayout: false
katex: true
title: "Lean 4 Verification Status — AAT"
heading: "Lean 4 Verification Status"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "All 7 parts of SHIGURE (Chapters 1–24, Appendices A–E, 221 numbered results) are formalized in Lean 4 with zero sorry—including source counts, axiom checks, and the chapter-by-chapter theorem index."
description: "Lean 4 formalization status of the SHIGURE monograph: coverage across all 7 parts, source counts, axiom checks, and chapter-by-chapter mapping of all 221 theorems."
order: 148
llmsLabel: "Lean 4 Verification Status (EN)"
---

## Coverage by part

The Lean kernel checks each proof against its stated type, including its hypotheses. Every numbered theorem, proposition, corollary, and lemma across all 7 parts (**{{ theoremIndex.totalTheorems }} results** in Chapters 1–24 and Appendices A–E) is formalized under `Formal/SHIGURE/`.

| Part | Chapters | Formalized theorems |
| --- | --- | --- |
| I · Laws and meaning | 1–3, Appendix A | [Models, interpretations and gluing](#part-i) |
| II · Families and Law geometry | 4–6, Appendix B | [Coefficient realizations, quantity models and moduli](#part-ii) |
| III · Semantics-preserving changes | 7–9 | [Changes, diagram completions and lifts](#part-iii) |
| IV · Local changes and repairs | 10–13, Appendix C | [Two-direction descent, Ariadne, obstructions and fragments](#part-iv) |
| V · Transport and diagnostics | 14–16, Appendix D | [Exact transport, normalization, diagnostics and spectral roots](#part-v) |
| VI · Observation | 17–21 | [Occurrence identity, partial presentations, revision, sufficiency and repair](#part-vi) |
| VII · Reconstruction | 22–24, Appendix E | [Local reconstruction, Hankel realizations, uniform finiteness and change paths](#part-vii) |

## Source inventory

[Revision {{ theoremIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ theoremIndex.revision }}/Formal/SHIGURE) contains the following `.lean` files under `Formal/SHIGURE/`. The top level includes `Part3.lean`–`Part7.lean` and the audit tests.

{% include "lean-counts.njk" %}

The last two columns count source lines beginning with `theorem` or `lemma`, and with `def`, `structure`, `inductive`, `class` or `abbrev` respectively, after stripping comments, whitespace, attributes and modifiers. These figures include auxiliary declarations. One monograph theorem may use many such declarations.

## Axiom checks

The [audit command]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxioms.lean) checks transitive dependencies against `propext`, `Classical.choice` and `Quot.sound`. The [audit entry point]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AxiomAudit.lean) imports the topic-specific checks across all seven parts. The source contains zero `sorry` placeholders. Its one custom axiom belongs to a [negative test]({{ site.repository }}/blob/{{ theoremIndex.revision }}/Formal/SHIGURE/AssertStandardAxiomsTest.lean#L34) that checks whether the audit rejects a forbidden dependency.

## From proof to computation

A mathematical proof establishes a result under its hypotheses. [ArchSig](../../archsig/) evaluates a particular query on supplied data. Its verdicts are `established`, `refuted` and `undetermined`. Missing observations, an empty completion fiber, unmet applicability conditions or a computation limit can leave a query undetermined. A measured zero is a numerical result.

## Theorem-to-Lean Index (All {{ theoremIndex.totalTheorems }} Results)

Each row links a numbered theorem, proposition, corollary, or lemma in the monograph to its primary Lean 4 declaration in `Formal/SHIGURE/` at [revision {{ theoremIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ theoremIndex.revision }}/Formal/SHIGURE). The rightmost column notes how many Lean files in that chapter's formalization contribute to that result.

{% include "lean-anchors.njk" %}
