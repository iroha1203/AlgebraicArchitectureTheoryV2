---
layout: research.njk
lang: en
navSection: status
monographLayout: false
katex: true
title: "Formal Anchors Audit Index — AAT"
heading: "Formal Anchors Audit Index"
eyebrow: "AAT // FORMAL ANCHORS"
abstract: "Follow a monograph section to a related Lean declaration and the line registering it for an axiom check."
description: "Selected SHIGURE definitions and theorems with links to the Lean 4 source and axiom audit."
order: 149
llmsLabel: "AAT Formal Anchors Audit Index (EN)"
---

Each row connects a section to one example, definition or theorem. The declaration link opens its statement at [revision {{ leanIndex.revision | truncate(9, true, "") }}]({{ site.repository }}/tree/{{ leanIndex.revision }}/Formal/SHIGURE). The audit link opens the corresponding entry in `#shigure_assert_standard_axioms_of`. Read the statement for its hypotheses and conclusion.

{% include "lean-anchors.njk" %}

## Beyond Part III

The monograph continues with [local changes and repairs](../ch10-descent-of-realizations-and-changes/), [transport and comparison](../ch14-transport-along-readings/), [observation](../ch17-occurrence-identity/) and [reconstruction](../ch22-reconstruction-from-local-models/). The [verification status](../status/) distinguishes coverage by part from the individual declarations listed here.
