---
layout: research.njk
lang: en
navSection: status
monographLayout: false
katex: true
title: "Lean 4 Verification Status — AAT"
heading: "Lean 4 Verification Status"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "Explore which parts of SHIGURE have Lean modules, how the kernel checks proofs and how to inspect their axioms."
description: "Lean 4 coverage of the SHIGURE monograph, source counts and axiom checks."
order: 148
llmsLabel: "Lean 4 Verification Status (EN)"
---

## Coverage by part

The Lean kernel checks a proof against its stated type, including its hypotheses. The [declaration index](../formal-anchors/) pairs selected monograph sections with their Lean statements and axiom checks.

| Part | Chapters | Lean sources |
| --- | --- | --- |
| I · Laws and meaning | 1–3, Appendix A | [Models, interpretations and gluing](../formal-anchors/#part-i) |
| II · Families and Law geometry | 4–6, Appendix B | [Coefficient realizations, quantity models and moduli](../formal-anchors/#part-ii) |
| III · Semantics-preserving changes | 7–9 | Formalization in progress. [Changes, diagram completions and lifts](../formal-anchors/#part-iii) |
| IV · Local changes and repairs | 10–13, Appendix C | No dedicated Part IV modules in this revision |
| V · Transport and diagnostics | 14–16, Appendix D | No dedicated Part V modules in this revision |
| VI · Observation | 17–21 | No dedicated Part VI modules in this revision |
| VII · Reconstruction | 22–24, Appendix E | No dedicated Part VII modules in this revision |

## Source inventory

[Revision {{ leanIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ leanIndex.revision }}/Formal/SHIGURE) contains the following `.lean` files under `Formal/SHIGURE/`. The top level includes `Part3.lean` and the audit tests.

{% include "lean-counts.njk" %}

The last two columns count source lines beginning with `theorem` or `lemma`, and with `def`, `structure`, `inductive`, `class` or `abbrev` respectively, after stripping comments, whitespace, attributes and modifiers. These figures include auxiliary declarations. One monograph theorem may use many such declarations.

## Axiom checks

The [audit command]({{ site.repository }}/blob/{{ leanIndex.revision }}/Formal/SHIGURE/AssertStandardAxioms.lean) checks transitive dependencies against `propext`, `Classical.choice` and `Quot.sound`. The [audit entry point]({{ site.repository }}/blob/{{ leanIndex.revision }}/Formal/SHIGURE/AxiomAudit.lean) imports the topic-specific checks. The source contains zero `sorry` placeholders. Its one custom axiom belongs to a [negative test]({{ site.repository }}/blob/{{ leanIndex.revision }}/Formal/SHIGURE/AssertStandardAxiomsTest.lean#L34) that checks whether the audit rejects a forbidden dependency.

## From proof to computation

A mathematical proof establishes a result under its hypotheses. [ArchSig](../../archsig/) evaluates a particular query on supplied data. Its verdicts are `established`, `refuted` and `undetermined`. Missing observations, an empty completion fiber, unmet applicability conditions or a computation limit can leave a query undetermined. A measured zero is a numerical result.
