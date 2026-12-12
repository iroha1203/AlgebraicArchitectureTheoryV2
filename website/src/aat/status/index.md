---
layout: research.njk
lang: en
navSection: status
monographLayout: false
katex: true
title: "Lean 4 Verification Status — AAT"
heading: "Lean 4 Verification Status"
eyebrow: "AAT // FORMAL VERIFICATION"
abstract: "Machine-checked Lean 4 verification inventory of SHIGURE in Formal/SHIGURE/, distinguishing kernel-checked proofs from monograph theorems currently queued as future formalization obligations."
description: "Accurate, repository-grounded Lean 4 verification status for Algebraic Architecture Theory (SHIGURE) under Formal/SHIGURE/."
order: 148
llmsLabel: "Lean 4 Verification Status (EN)"
---

Machine-checked formalization of the SHIGURE monograph lives in `Formal/SHIGURE/` in the repository. In accordance with our scientific reporting discipline, we distinguish **kernel-checked Lean 4 proofs**, **monograph proofs not yet formalized in Lean 4 (future proof obligations)**, and **empirical/tooling observations**.

## Snapshot Metrics (`Formal/SHIGURE/`)

Inspected directly from the `Formal/SHIGURE/` source tree:

| Metric | Value | Notes |
| --- | --- | --- |
| Total `.lean` source files | **2,583** | Root (4) + `AxiomAudit/` (56) + `Part1/` (114) + `Part2/` (710) + `Part3/` (1,699) |
| `theorem` / `lemma` declarations | **17,987** | 1,874 in Part 1 · 5,985 in Part 2 · 10,065 in Part 3 · 63 in root/audit |
| `def` / `structure` / `inductive` / `class` / `abbrev` | **15,447** | 1,542 in Part 1 · 4,699 in Part 2 · 9,201 in Part 3 · 5 in root |
| `sorry` occurrences | **0** | Zero unfinished proof holes across all 2,583 files |
| Custom `axiom` declarations | **0** | Only standard Lean 4 axioms permitted |
| Axiom-audit modules (`Formal/SHIGURE/AxiomAudit/`) | **56** | Aggregated in `Formal/SHIGURE/AxiomAudit.lean` |

## Standard-Axioms-Only Kernel Audit

`Formal/SHIGURE/AssertStandardAxioms.lean` defines the elaboration command `#shigure_assert_standard_axioms_only`, which traverses the transitive kernel dependencies of every audited declaration (including private declarations and imported theorem proof bodies) and rejects any dependency outside Lean 4's three standard axioms:

- `propext` (propositional extensionality)
- `Classical.choice` (classical choice)
- `Quot.sound` (quotient soundness)

The top-level entry point `Formal/SHIGURE/AxiomAudit.lean` imports all 56 per-part and per-topic audit modules under `Formal/SHIGURE/AxiomAudit/` and executes `#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit`.

## Coverage by Monograph Part

| Monograph Part | Chapters | Formalization Status | `Formal/SHIGURE/` Location | Files / Theorems |
| --- | --- | --- | --- | --- |
| **Part I** · Foundations of Laws & Meaning | Ch. 1–3, App. A | **Kernel-checked in Lean 4** | `Formal/SHIGURE/Part1/` | 114 files · 1,874 theorems |
| **Part II** · Families & Law Geometry | Ch. 4–6, App. B | **Kernel-checked in Lean 4** | `Formal/SHIGURE/Part2/` | 710 files · 5,985 theorems |
| **Part III** · Semantic-Preserving Changes | Ch. 7–9 | **Kernel-checked in Lean 4** | `Formal/SHIGURE/Part3/` + `Part3.lean` | 1,699 files · 10,065 theorems |
| **Part IV** · Local Changes, Repairs & Obstructions | Ch. 10–13, App. C | **Monograph proved · Lean formalization queued** | *(Part III already formalizes conditional repairs, effective descent for polynomial realizations, and diagram completions)* | — |
| **Part V** · Transport, Comparison & Diagnostics | Ch. 14–16, App. D | **Monograph proved · Lean formalization queued** | *(Part III includes primitive comparisons, base-change transport, and comparison equivalence)* | — |
| **Part VI** · Observation & Necessary Information | Ch. 17–21 | **Monograph proved · Lean formalization queued** | — | — |
| **Part VII** · Reconstruction & Finite Determination | Ch. 22–24, App. E | **Monograph proved · Lean formalization queued** | *(Part II includes minimal realization sharpness and input/output words)* | — |

> **Scope discipline:** Entries marked *"Monograph proved · Lean formalization queued"* have complete mathematical proofs in the monograph (`docs/aat/algebraic_geometric_theory/`), but do not yet have dedicated Part IV–VII modules in `Formal/SHIGURE/`. Tooling outputs from ArchSig (`tools/archsig/`) are computational executions of the SHIGURE engine, not Lean kernel proofs.

## Claim Taxonomy

To keep claims unambiguous across the monograph, Lean formalization, and ArchSig engine:

1. **Kernel-checked (`Formal/SHIGURE/`)** — Machine-checked by the Lean 4 kernel with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). See the [Formal Anchors Audit Index](../formal-anchors/) for concrete module and declaration anchors.
2. **Proved in Monograph (`docs/aat/algebraic_geometric_theory/`)** — Mathematically proved within the self-contained 7-part canon; queued as future Lean 4 proof obligations where not yet ported to `Formal/SHIGURE/`.
3. **Engine Execution (`tools/archsig/`)** — Finite-domain verification, diagnostic computation, and repair search executed by the Rust SHIGURE engine (`established` / `refuted` / `undetermined`), explicitly preserving the distinction between `undetermined` (missing observation) and `0` (measured zero).

## Next Steps

- Browse concrete module-to-declaration mappings in the [Formal Anchors Audit Index](../formal-anchors/).
- Read the [SHIGURE Monograph Overview](../) or jump directly to [Part I](../ch01-atoms-laws-theories/), [Part II](../ch04-coefficient-realizations/), or [Part III](../ch07-semantic-changes-and-composition/).
