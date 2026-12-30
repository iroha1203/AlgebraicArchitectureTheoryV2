# Why ArchSig?

[日本語版はこちら](WHY_ARCHSIG.jp.md) | [README (English)](README.md)

The difference between the **SHIGURE engine** inside **ArchSig** and static analysis, formal methods, and Lean theorem proving becomes clear when you look at **what mathematical object each operates on**, **what it computes**, and **how its outputs are used**.

The SHIGURE engine is a Rust implementation of **SHIGURE**—the latest edition of Algebraic Architecture Theory (AAT) incorporating schemes and stacks—designed to provide mathematical computation over software architecture. ArchSig delivers that computational capability to everyday engineering as a standalone single-binary CLI and bundled AI agent SKILLs.

---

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

> Note: Formal methods is a broad umbrella that includes theorem proving in Lean. They are separated here to clarify their distinct roles.

---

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
- **Strength**: Computing not only consistency verdicts, but also solution spaces, repair candidates, change composition, and required follow-up observations from one unified mathematical structure.
- **Core question**: *"What can be derived from this architecture?"*

---

## 3. Comparing on the Same Problem

Consider a scenario where **multiple AI agents are concurrently modifying different services for a cross-service specification change**.

| Approach | Example Output |
| --- | --- |
| **Static analysis** | Type mismatches, dependency graphs, and call sites |
| **Formal methods** | An execution trace (counterexample) reaching an invalid state that violates an invariant |
| **Lean theorem proving** | A proof that a conservation law holds for every permitted operation |
| **SHIGURE engine (ArchSig)** | Preservation conditions for each change, composability across changes, obstructions blocking integration, concrete repair candidates, and the minimal next observations needed |

What sets the SHIGURE engine apart is that it does not stop at detecting a problem—it **mathematically derives the next work required to resolve it**. Moreover, diagnostics (`verify`), repair search (`solve`), concurrent change composition (`compose`), and post-edit re-verification (`diff` / `verify`) connect directly within a single mathematical system.

---

## 4. Relationship with Lean: Producing vs. Using Mathematics

Lean and the SHIGURE engine are not merely alternatives; they stand in a **producer–consumer** relationship.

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

Writing Lean proofs directly for an individual software project means formulating the mathematical problem and proving it in the Lean kernel separately for each project. In the SHIGURE engine, generalized mathematical results are accumulated as reusable computation algorithms. Within the SHIGURE engine's applicability bounds, engineers can **determine whether properties hold through exact computation grounded in proved general theory—together with inspectable audit evidence (`evidence`)—without writing bespoke theorem proofs for each codebase**.

In this sense, the SHIGURE engine **amortizes mathematical cost** across software projects. Because the engine is implemented in Rust rather than Lean for speed and practical integration, it does not carry Lean kernel-level theorem-proving guarantees—instead, it brings exact computation grounded in proved general theory directly into everyday development.

---

## 5. Standalone Core and Hub for Existing Tools

ArchSig is designed to work **standalone**—completing rule verification, diagnostics, repair search, change composition, and impact analysis on its own—while also serving as a **hub** that connects upstream and downstream tools in a clean 3-layer architecture:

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

The SHIGURE engine does not need to solve every problem alone. Likewise, **observation fidelity to real source code** (tracked via `archsig.lock` freshness checks and re-observation), **mathematical theorem proofs** (Lean), and **Rust engine correctness** are treated as distinct guarantees and never conflated. When observations are missing or an input falls outside applicability bounds, ArchSig never guesses—it returns `undetermined` with explicit reason codes and next actions.

---

## 6. Why ArchSig Matters Alongside Modern LLMs

Modern frontier reasoning models can often solve small, self-contained checks or single-file arithmetic puzzles on their own. That is precisely why using ArchSig only for trivial equations or single-file layer checks understates what it is built for.

In real-world AI-driven engineering, ArchSig complements LLMs across five structural dimensions that standalone prompting cannot substitute:

1. **Millisecond deterministic CI at zero marginal cost**: Instead of spending tens of seconds and reasoning tokens on every commit, ArchSig gates PRs in tens of milliseconds at zero marginal API cost—with 100% byte-identical determinism across `--jobs` parallelism.
2. **Cryptographic audit evidence & tamper detection**: Rather than ephemeral prose judgments, every verdict produces source-anchored (`archsig.lock`) and self-digest-verified `evidence.json` artifacts showing exactly why a property held or failed.
3. **Context & QA test compression on large codebases**: Pinpointing only violated files and hunk-precise impacted Laws (`git diff -U0 | archsig diff --impact --changed-diff -`) avoids scanning healthy files and compresses PR QA test specifications (`verify --from-diff` / `plan-obs --test-cases --from-diff`). On small scalar-only models, full `verify` is already fast enough that baseline-loading overhead dominates; the incremental path shines on heavy pairwise/quantified checks and QA test compression.
4. **Unified IR amortization & automatic drift tracking**: One concise model drives verification, localization, zero-regression repair, impossibility proofs, concurrent PR merging, QA test design, and TLA+ export. That single model also covers `verify --include-optional` for blocking vs. advisory checks, `solve --each-violating` for multi-subject repair, and `lock --relocate` for pure line shifts.
5. **Fail-closed convergence against LLM observation drift**: On ambiguous semantic code paths, independent LLM readings can flip verdicts. ArchSig blocks silent `llm_candidate` overwrites of `static_analysis` slots and supports finite `Text` and enum candidate triage. Multiple observer snapshots can be compared via `triage --compare` to isolate verdict-flipping slots and promoted via `record --adopt` (`observed via human_adopted`).

### Practical Boundaries (What ArchSig Is—and Is Not—For)

- **Continuous compliance & production hardening, not CVE fuzzing**: ArchSig excels at auditing gaps between your production security/compliance profile and framework development defaults or semantic pitfalls (such as implicit type coercion) with exact source anchors. It does not replace upstream CVE fuzzers, dynamic security scanners, or runtime profiling.
- **Complementary to linters and real tests**: Keep single-file syntax/type checks in existing linters (ingesting confirmed facts as `static_analysis`), and treat model verification (`exact_algebraic_model` / `bounded_model_check`) alongside—never as a substitute for—unit/integration tests and runtime verification.

---

## 7. Start Casually: All You Need Is a Single PRD

Comparing ArchSig with formal methods and theorem provers can make it sound like a heavy tool that demands specialized mathematical training. In day-to-day engineering, however, the barrier to entry is quite different:

- **Static analysis (linters, type checkers)**: Easy to adopt in daily work, but largely limited to single-language syntax, types, and static structure
- **Formal methods (TLA+, Alloy, etc.)**: Powerful, yet writing and maintaining standalone formal models often carries a steep learning curve
- **Lean theorem proving**: Built for formal mathematical proofs, making it hard to drop directly into everyday feature development
- **ArchSig**: The SHIGURE engine handles the mathematics under the hood—**you do not need to know algebraic geometry or write formal specifications from scratch**

With the bundled AI agent SKILLs ([`archsig-spec-check`](skills/archsig-spec-check/SKILL.md), [`archsig-diff-check`](skills/archsig-diff-check/SKILL.md), [`archsig-design-explore`](skills/archsig-design-explore/SKILL.md), [`archsig-test-design`](skills/archsig-test-design/SKILL.md), and others), you can start casually from **a single PRD, the bundled production hardening profile (`profile-production-hardening` with `verify --include-optional`), or a cross-service invariant** alongside your existing repository.

Your AI agent reads the spec and codebase to build the schema, Laws, and ArchMap, while ArchSig computes consistency, zero-regression repairs, and diff-scoped QA test specifications. From that lightweight start, you can grow naturally into multi-observer convergence (`triage --compare` -> `record --adopt`), 3+ branch PR merge checks, pre-implementation future-resilience comparisons, zero-downtime staged migrations, and TLA+ round-trip verification.

---

## 8. The Core Distinction

Expressed as concisely as possible:

| Technology | Essence |
| --- | --- |
| **Static analysis** | Makes software **analyzable** |
| **Formal methods** | Makes software properties **verifiable** |
| **Lean** | Makes mathematical propositions **provable** |
| **SHIGURE engine (ArchSig)** | Makes software architecture **computable** |

Existing approaches all offer computational capabilities of their own. The SHIGURE engine, however, exists specifically to provide a **mathematical structure and computational system native to software architecture**.

Just as structural mechanics underpins civil engineering and control theory underpins control engineering, software architecture can have a mathematics for computing directly over its design objects. AAT builds that mathematics, the SHIGURE engine makes it executable, and ArchSig puts it to work in everyday software development.

Rather than simply extending verification techniques, ArchSig and SHIGURE aim to establish **computational engineering for software architecture**.

---

## Where to Go Next

- [README (English)](README.md) — Full-lifecycle coverage (everyday basics through advanced workflows) and coupled timeout-chain repair demo
- [User Manual Chapter 1: Overview & Core Concepts](manual/en/01-overview.md) — Unified DSL, three-valued verdicts, six core terms, and full-lifecycle scope
- [User Manual Chapter 2: Quickstart](manual/en/02-quickstart.md) — Getting started with the bundled SKILLs and CLI
- [User Manual Chapter 5: Practical Use Cases](manual/en/05-use-cases.md) — Thirteen progressive playbooks from everyday basics through coupled repair, 3-branch PR merging, cross-domain hardening, and TLA+ bridging
