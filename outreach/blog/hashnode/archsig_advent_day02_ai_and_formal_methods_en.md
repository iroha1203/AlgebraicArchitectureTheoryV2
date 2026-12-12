<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Essay / Philosophy (ArchSig Advent Calendar 2026 — Day 2: Philosophy & Positioning)
- Target audience: Software engineers and architects using AI coding agents in daily work, and developers interested in formal methods or TLA+ who find them too heavy for everyday use. No prior background in mathematics or formal methods is assumed.
- Takeaways:
  1. The real bottleneck in AI-driven development is no longer writing speed, but the collapse of "structural calculation inside human heads."
  2. Formal methods failed to enter daily engineering not because they are weak, but because of their modeling costs—and the rise of LLMs flips that equation into mutual complementarity.
  3. ArchSig separates reading from calculation and treats source code as the Single Source of Truth (SSOT), which naturally eliminates TLA+'s modeling overhead as well.
  4. Where ArchSig sits alongside static analysis, LLM-only review, formal methods, and Lean theorem proving ("analyzable, verifiable, provable" -> "computable"), and the discipline of stating only what can be established.
-->

# ArchSig: AI-Driven Development and Formal Methods

*Why software architecture needs a mathematical calculation kernel in the age of AI coding agents.*

> **ArchSig Advent Calendar 2026 — Day 2**
> Yesterday on Day 1, I introduced ArchSig v0.6.0 with an overview and a live demo. Today on Day 2, let's step back and talk about philosophy and positioning: why AI-driven development calls for formal methods and a mathematical calculation kernel more than ever.

---

## Structural Calculation Inside Human Heads Can No Longer Keep Up

Civil engineering has structural calculation. Engineers compute loads, stresses, and safety margins mathematically to make sure a building will not collapse.

In software engineering, who has been doing that structural calculation until now? Human heads.

We chose clear names, separated layers, and applied well-known design patterns. By keeping code readable, we relied on experienced engineers to read through diffs and confirm that the whole system's meaning stayed intact. Aesthetic design worked because human code review could still keep pace.

AI coding agents quietly broke that assumption.

AI now writes code faster than humans can read it. Multiple agents open pull requests in parallel, and changes that are green in isolation break the architecture the moment they are merged. The bottleneck has shifted from **"how do we write this?"** to **"how do we know we haven't broken the properties we care about, and how do we decide the right fix?"**

Brute-force line-by-line human review no longer scales. On the other hand, asking another LLM to check whether a diff violates the spec only checks probabilistic generation with probabilistic guesswork. Its judgment shifts from run to run, and subtle conflicts across parallel PRs slip right through.

What we need now is not a reassuring impression that things "probably look fine." We need **structural calculation**—where the same inputs always produce the same answer.

---

## Formal Methods Were Right—Their Modeling Cost Was Just Too High

Software engineering has long had rigorous tools for this: formal methods such as TLA+, Alloy, Coq, and Lean. Their power to catch concurrency bugs and distributed-system failures before implementation has been proven again and again.

Yet formal methods rarely became part of everyday development. Not because the technology is weak, but because maintaining a separate model outside the code carries **three heavy modeling costs**:

1. **The cost of writing** — You must hand-write a formal model in a specialized notation alongside the implementation.
2. **The cost of keeping it alive (dual maintenance)** — Whenever requirements change, you have to update both the code and the formal model. As soon as a team gets busy, the model drifts and rots.
3. **The cost of bringing results back ("find-and-stop")** — Even when a model checker produces a counterexample, humans still have to translate it back to code, figure out the minimal repair, and reason about how it composes with other branches.

Formal methods were right. They were simply too heavy to move at the pace of daily engineering.

---

## The Reversal in the AI Era: LLMs and Formal Methods Complement Each Other

AI coding agents flipped that equation. LLMs and formal methods are not rivals; each covers the other's exact weakness.

- **LLMs open the door to formal methods.** Reading source code and specifications to extract business intent, usage context, observed facts, and draft rules is what LLMs do best. The upfront cost of modeling has dropped dramatically.
- **A mathematical calculation kernel backs up LLMs.** Guaranteeing whether an integer constraint has a solution, or whether two concurrent changes preserve an invariant when composed, is where LLMs struggle. Handing that work to a deterministic engine prevents probabilistic drift from becoming an architectural failure.

Probabilistic reading and mathematical reproducibility can coexist—if their responsibilities are strictly separated.

AI agents can run 24 hours a day without getting tired. That makes it tempting to spend their effort cranking out more features. Instead, **we should convert the cheapness of machine labor into rigor, not sheer volume.** For the first time, the conditions are in place for formal methods to step down from special-occasion ceremonies into everyday engineering tools.

---

## ArchSig's Approach

**ArchSig** is the tool we built at this intersection.

ArchSig intentionally includes no language-specific parser or AST analyzer. Instead, it cleanly separates **reading** from **calculation**:

- **AI agents and static analyzers do the reading.** Across TypeScript, Python, Go, Rust, SQL, and configuration files—regardless of language or framework—observed facts (Atoms) and their usage context are recorded in a language-agnostic Unified DSL.
- **The SHIGURE engine does the calculation.** From those observed facts and the properties you want to preserve (Laws), a standalone single-binary Rust CLI (requiring no external runtime) computes architectural consistency—always returning the same verdict and auditable `evidence` for the same inputs.
- **It does not stop at finding violations.** Within the same mathematical framework, it computes minimal repair candidates, checks whether parallel PRs compose safely, and identifies the minimal next facts to inspect when information is incomplete.

Important design decisions stay with your codebase as computable specifications rather than decaying in a wiki. Nor do you need to hand-write math or formal syntax up front: you can start from a single PRD and an existing repository using the bundled AI agent SKILLs.

---

## Treating Source Code as the Single Source of Truth (SSOT)

One design principle sits underneath all of this: **source code itself is the Single Source of Truth (SSOT) for the current implementation.**

Every observed fact in an `ArchMap` is anchored to a file path, line range, and excerpt hash, with `archsig.lock` tracking freshness automatically. Pure line shifts are followed without friction, and when code actually changes, only the affected rules need re-checking. Source code remains the reference reality, and observations follow it like a shadow.

**As a natural consequence of making source code the SSOT, ArchSig also resolves the modeling cost of established formal methods like TLA+.**

ArchSig does not try to replace TLA+. For exhaustive state-space exploration of concurrency races and deadlocks, TLA+ (TLC) is unmatched. The barrier was never TLC's strength—it was having to hand-write and maintain a separate `.tla` model just to use it.

When observed facts and Laws synchronized with your source code are already at hand in the Unified DSL, the picture changes. The moment you need concurrency or deadlock checks, ArchSig automatically derives `.tla`, `.cfg`, and a correspondence mapping directly from the Unified DSL—or even from a repair candidate (`archsig tla export`). Counterexamples and verification results from TLC flow straight back into ArchSig as raw model values (`archsig tla ingest`).

No hand-written `.tla` files, no dual maintenance, and no manual translation of counterexamples. You call on TLA+ only when you need it. Being self-contained on its own while serving as a hub for existing tools falls straight out of the SSOT principle. (We will walk through the concrete workflow on Day 11.)

```text
[Upstream: Observation Layer (optional, pluggable)]
  Static analysis, type checkers, LLM reading ── extract facts from source code
            │
            ▼
[Core: ArchSig (SHIGURE engine — standalone, language-agnostic)]
  Uniform calculation of verification, minimal repair, PR composition, and observation plans
            │
            ▼
[Downstream: Specialized Verification Layer (optional, pluggable)]
  TLA+ (TLC) ── bidirectional integration for concurrency & deadlock exploration
```

---

## From "Analyzable, Verifiable, Provable" to "Computable"

The clearest way to position ArchSig alongside existing approaches is to ask **what each turns software into**:

| Approach | Primary Target | What It Makes Software | Core Question |
| --- | --- | --- | --- |
| **Static Analysis** (linters, type checkers) | Code syntax & types | **Analyzable** | What is in the code? |
| **LLM-Only Review** | Diffs & natural-language intent | *(Probabilistic reading & guesswork)* | Does this diff look reasonable? |
| **Formal Methods** (TLA+, Alloy) | Standalone formal state models | **Verifiable** | Do state transitions satisfy the property? |
| **Lean Theorem Proving** | Mathematical propositions | **Provable** | Can this proposition be proved? |
| **ArchSig (SHIGURE)** | Architecture (observations & Laws) | **Computable** | What structures, repairs, and compositions hold? |

Consider multiple AI agents modifying several services in parallel. Static analysis pinpoints type mismatches and call sites; formal methods produce counterexample traces to bad states; ArchSig computes preservation conditions, merge compatibility, minimal repairs, and the next facts to inspect within one unified system.

Note also that **Lean theorem proving** and the **SHIGURE engine** are not competitors—they are **the side that proves the theory and the side that runs it as computation**. Rather than writing a custom proof for every project, we formalize and prove the general theory (AAT / SHIGURE) once in Lean 4, and implement its algorithms in Rust so teams can reuse them daily through a standard CLI.

---

## Stating Only What Can Be Established: Two More Disciplines

Standing on top of SSOT are two further disciplines.

First, **never mix observation with conclusion.** Neither an AI agent nor a human is allowed to inject a verdict like "this is inconsistent" into the input. You record only raw facts (Atoms) and their provenance (`static_analysis`, `llm_candidate`, `runtime_observation`, `human_adopted`); the SHIGURE engine computes the conclusion itself. What if an LLM misreads the code? Because machine-confirmed static facts and LLM candidates are kept strictly separate, any disagreement surfaces as a minimal conflict set so humans only have to adjudicate the real discrepancy. The same discipline holds when ingesting TLC logs: ArchSig imports raw metrics rather than conclusion labels, and never silently upgrades a bounded search pass into an unbounded general proof.

Second, **stay silent where you cannot speak.** Reading an entire large codebase up front is unrealistic. ArchSig runs even with unread parts left open, but it never fills missing values with `0` or `false`, nor guesses that things are "probably fine." Every verdict is strictly three-valued: `established`, `refuted`, or **`undetermined`**. Measuring zero and not having measured are never conflated. When information is insufficient, ArchSig honestly returns `undetermined` and computes the minimal next observation needed to settle the question.

---

## A New Division of Labor: Humans, AI, and Mathematics

AI reads and implements. The mathematical engine computes, illuminating boundaries and viable options. Humans decide what properties must hold (Laws) and take responsibility for choosing among the remaining options.

Just as civil engineering has structural mechanics and control engineering has control theory, software architecture deserves mathematics that computes directly over its design objects. This is not merely an extension of verification techniques—it is an effort to establish **computational engineering for software architecture**, so that we can speak about the software that runs our world not through intuition and guesswork, but in words and calculations we can stand behind.

Tomorrow on **Day 3: "Inside the SHIGURE Engine (Part 1: The Mathematics)"**, we will dive into what actually powers that calculation kernel—and why algebraic geometry (schemes and stacks) turned out to be the right foundation.

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
