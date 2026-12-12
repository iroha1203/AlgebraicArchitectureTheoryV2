---
layout: archsig.njk
lang: en
navSection: why
docsLayout: true
title: "Why ArchSig? — ArchSig v0.6.0"
heading: "Why ArchSig?"
eyebrow: "PRODUCT // WHY ARCHSIG"
description: "How ArchSig and the SHIGURE engine differ from static analysis, standalone LLM code reviews, formal methods, and Lean theorem proving."
order: 201
llmsLabel: "Why ArchSig (EN)"
---

The difference between the **SHIGURE engine** inside **ArchSig** and static analysis, formal methods, and Lean theorem proving becomes clear when you look at **what mathematical object each operates on**, **what it computes**, and **how its outputs are used**.

The SHIGURE engine is a Rust implementation of **SHIGURE**—the latest edition of Algebraic Architecture Theory (AAT) incorporating schemes and stacks—designed to provide mathematical computation over software architecture. ArchSig delivers that computational capability to everyday engineering as a standalone single-binary CLI and 6 bundled AI agent SKILLs.

## 1. High-Level Comparison

| Dimension | Static Analysis | Formal Methods (TLA+, Alloy, etc.) | Lean Theorem Proving | SHIGURE Engine (ArchSig) |
| --- | --- | --- | --- | --- |
| **Primary target** | Source code | Formal specifications & behavior | Mathematical propositions | Software architecture |
| **Mathematical foundation** | Graph theory, abstract interpretation, etc. | Mathematical logic, state-transition systems, etc. | Dependent type theory | Algebraic geometry, sheaf theory, schemes, stacks |
| **Core inputs** | Source code | Formal models | Definitions & propositions | Atom definitions, Laws, ArchMaps |
| **Primary outputs** | Analysis results & violations | Verdict & counterexamples | Machine-checked proofs | Structures, solutions, obstructions, morphisms |
| **Core question** | What is in the code? | Does the property hold? | Can this proposition be proved? | What structures or changes are feasible? |
| **Repair search** | Analyzer-dependent | Method-dependent | Constructed case by case | Built-in computation (`solve`) |
| **Change composition** | Limited | Modeled case by case | Constructed case by case | Built-in computation (`compose`) |
| **Observation sufficiency** | Analyzer-dependent | Formulated case by case | Formulated case by case | Built-in computation (`plan-obs`) |
| **Primary use** | Implementation & CI | Specification design & verification | Mathematics & rigorous proofs | Understanding, design, implementation, review, integration |

> Formal methods is a broad umbrella that includes theorem proving in Lean. They are separated here to clarify their distinct roles.

## 2. Each Approach

### Static Analysis

Analyzes properties directly expressed in source code.

```text
Source code ──▶ Analyzer ──▶ Analysis results & violations
```

- **Focus**: Types, dependencies, control flow, data flow, reachability, and similar syntactic or static properties.
- **Strength**: Mechanical extraction of facts and structural properties already present in code.
- **Core question**: *"What properties does this code have?"*

### Formal Methods (TLA+, Alloy, etc.)

Verifies whether a formal model satisfies required behavioral properties.

```text
Formal specification ──▶ Model checker ──▶ Verdict & counterexamples
```

- **Focus**: State transitions, invariants, deadlocks, and liveness. TLA+, Alloy, and Quint are representative tools.
- **Strength**: Exhaustive exploration of state spaces to uncover subtle concurrency or behavioral counterexamples.
- **Core question**: *"Does this system satisfy the required properties?"*

### Lean Theorem Proving

Proves the correctness of mathematical propositions formally.

```text
Definitions & propositions ──▶ Proof construction & kernel check ──▶ Machine-checked proof
```

- **Focus**: General theorems derived from definitions and assumptions on a general-purpose foundation that also supports computable mathematics.
- **Strength**: Rigorous kernel-level verification of mathematical truth.
- **Core question**: *"Is this mathematical claim true?"*

### SHIGURE Engine (ArchSig)

Treats software architecture itself as a mathematical object of computation.

```text
Atom definitions (schemas) + Laws (properties to preserve) + ArchMaps (observations)
    ──▶ Architectural geometry (objects, morphisms, local structures)
    ──▶ Consistency, obstructions, repair candidates, change composition, next observations
```

- **Focus**: Shared structures built from observed facts (Atoms) and properties to preserve (Laws), together with changes and correspondences across local scopes.
- **Strength**: Computing consistency verdicts, solution spaces, repair candidates, change composition, and required follow-up observations from one unified mathematical structure.
- **Core question**: *"What can be derived from this architecture?"*

## 3. Comparing on the Same Problem

Consider a scenario where **multiple AI agents are concurrently modifying different services for a cross-service specification change**.

| Approach | Example Output |
| --- | --- |
| **Static analysis** | Type mismatches, dependency graphs, and call sites |
| **Formal methods** | An execution trace (counterexample) reaching an invalid state that violates an invariant |
| **Lean theorem proving** | A proof that a conservation law holds for every permitted operation |
| **SHIGURE engine (ArchSig)** | Preservation conditions for each change, composability across changes, obstructions blocking integration, concrete repair candidates, and the minimal next observations needed |

The SHIGURE engine goes beyond detecting a problem—it **mathematically derives the next work required to resolve it**. Diagnostics (`verify`), repair search (`solve`), concurrent change composition (`compose`), and post-edit re-verification (`diff` / `verify`) connect directly within a single mathematical system.

## 4. Relationship with Lean: Producing vs. Using Mathematics

Lean and the SHIGURE engine stand in a **producer–consumer** relationship.

```text
                AAT / SHIGURE
     Mathematics of Software Architecture
     (definitions, constructions, theorems)
             ╱                ╲
  Formalization &          Algorithmic
      proofs              implementation
           ╱                    ╲
          ▼                      ▼
        Lean              SHIGURE Engine
  Guarantees mathematical   Rust engine built on
       correctness          proved general theory
                                 │
                                 ▼
                              ArchSig
               Delivers architectural computation
         (design, verification, repair, review, merge)
```

Writing Lean proofs directly for an individual software project means formulating the mathematical problem and proving it in the Lean kernel separately for each project. In the SHIGURE engine, generalized mathematical results are accumulated as reusable computation algorithms. Within the SHIGURE engine's applicability bounds, engineers determine whether properties hold through exact computation grounded in proved general theory—together with inspectable audit evidence (`evidence`)—without writing bespoke theorem proofs for each codebase.

In this sense, the SHIGURE engine **amortizes mathematical cost** across software projects. Because the engine is implemented in Rust for speed and practical integration, its guarantees are distinct from Lean kernel-level theorem proofs—instead, it brings exact computation grounded in proved general theory directly into everyday development. To inspect the formal theory and Lean verification status, visit [SHIGURE Research (AAT)](../../aat/).

## 5. Standalone Core and Hub for Existing Tools

ArchSig works **standalone**—completing rule verification, diagnostics, repair search, change composition, and impact analysis on its own—while also serving as a **hub** that connects upstream and downstream tools in a clean 3-layer architecture:

```text
[Upstream: Observation Layer (optional, pluggable)]
  Static analyzers, type checkers, LSPs, and LLM code reading
  ── Observe facts and usage context from source code into ArchMaps with distinct provenance
            │
            ▼
[Core: ArchSig (SHIGURE engine — standalone, language-agnostic)]
  Unified mathematical computation over software architecture
  ── Verification, diagnostics, repair, design comparison, change composition, conflict triage, observation planning
            │
            ▼
[Downstream: Specialized Verification Layer (optional, pluggable)]
  TLA+ (TLC) and other formal methods
  ── Bidirectional integration for concurrency, reachability, deadlock, and liveness (archsig tla)
```

ArchSig ingests mechanically confirmed facts from static analyzers (`static_analysis`) alongside semantic reading candidates from LLMs (`llm_candidate`), computes architectural structure and changes in the SHIGURE engine, and bridges bidirectionally to specialized formal methods such as TLA+ when concurrency or liveness checks are needed. External tools remain optional extensions; standalone use requires no external toolchain.

Likewise, **observation fidelity to real source code** (tracked via `archsig.lock` freshness checks and re-observation), **mathematical theorem proofs** (Lean), and **Rust engine correctness** are treated as distinct guarantees and never conflated. When observations are missing or an input falls outside applicability bounds, ArchSig returns `undetermined` with explicit reason codes and next actions.

## 6. Start Casually: All You Need Is a Single PRD

In day-to-day engineering, the barrier to entry is designed to be lightweight:

- **Static analysis (linters, type checkers)**: Easy to adopt in daily work, focused on syntax, types, and static structure.
- **Formal methods (TLA+, Alloy, etc.)**: Powerful for concurrency and behavioral verification, with separate formal models to author and maintain.
- **Lean theorem proving**: Built for formal mathematical proofs and general theory verification.
- **ArchSig**: The SHIGURE engine handles the mathematics under the hood—you start from ordinary engineering requirements without writing algebraic geometry or formal specifications from scratch.

With the [6 bundled AI agent SKILLs](../skills/) (`archsig-spec-check`, `archsig-diff-check`, `archsig-design-explore`, `archsig-visualize`, `archsig-observe`, and `archsig-help`), you can start from **a single PRD, a spec note, or a set of rules you want to preserve** alongside your existing repository. Your AI agent reads the spec and codebase to build the schema, Laws, and ArchMap, while ArchSig computes consistency and repair candidates. From there, you can expand gradually into PR diff checks, multi-PR composition, static-analyzer intake, and TLA+ bridging.

## 7. The Core Distinction

Expressed as concisely as possible:

| Technology | Essence |
| --- | --- |
| **Static analysis** | Makes software **analyzable** |
| **Formal methods** | Makes software properties **verifiable** |
| **Lean** | Makes mathematical propositions **provable** |
| **SHIGURE engine (ArchSig)** | Makes software architecture **computable** |

Just as structural mechanics underpins civil engineering and control theory underpins control engineering, software architecture benefits from a mathematics for computing directly over its design objects. AAT builds that mathematics, the SHIGURE engine makes it executable, and ArchSig puts it to work in everyday software development—establishing **computational engineering for software architecture**.

## Where to Go Next

- [Architecture: Unified DSL & SHIGURE Engine](../architecture/) — Inside the three-layer separation, 7 Law primitives, and `archsig.lock` SSOT
- [Quick Start (First 15 Minutes)](../quickstart/) — Build or verify the binary and run the full billing invariant demo
- [6 Bundled SKILLs](../skills/) — Choose the right AI agent SKILL and explore `archsig-visualize`
- [Practical Use Cases](../docs/use-cases/) — End-to-end playbooks including multi-PR merge checks, conflict triage, and TLA+ bridging
