<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Essay / Reflection (2026 retrospective on AAT and ArchSig, and the road ahead)
- Target audience: Readers who followed the ArchSig Advent Calendar 2026, as well as engineers and researchers arriving on the final day who are interested in software architecture in the AI era, formal methods, and long-horizon solo+AI research and tooling. No prior background in algebraic geometry or Lean is assumed.
- Takeaways:
  1. The year of AAT and ArchSig was not a straight line of wins—it was a chain of walls hit, claims refuted, implementations torn down, and foundations rebuilt from the math up.
  2. The concrete turning points: naive "mystery theory" era -> Atom and Law -> real algebraic geometry with Lean 4 -> SAGA (352 loops and the Cape of Good Hope) -> the 5-week Annapurna climb and Rising Sea paper -> the ArchSig v0.6.0 setback (scrapped build, 600k-line Rust monolith, failing to beat existing tools) -> rewriting the mathematical text from scratch into SHIGURE.
  3. The next horizon: retiring SFT and FieldSig to fold software evolution directly into AAT (SHIGURE v2) and a single binary ArchSig v0.7.0 (explicitly noting that the v2 math is currently in design / paper-proof stage).
-->

# [Finale Special] A Year of AAT and ArchSig — From "Mystery Theory" Through a 600K-Line Setback to SHIGURE

*How a solo developer's 2026 journey—352 proof loops, a five-week Himalayan climb of theorems and refutations, a 600,000-line Rust monolith that failed to beat existing tools, and a ground-up mathematical rewrite—led to SHIGURE, ArchSig v0.6.0, and the next horizon.*

> **ArchSig Advent Calendar 2026 — Day 14 (Finale Special)**
> Across 14 days (Dec 12–25), this series has introduced **ArchSig v0.6.0** and the mathematical theory behind it. For the Christmas finale, I am looking back on **a year of AAT (Algebraic Architecture Theory) and ArchSig**. This post stands completely on its own—even if today is your first day here.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/) and the [GitHub repository](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2).

Merry Christmas!
The 14-day Advent Calendar that kicked off with the release of **ArchSig v0.6.0** on December 12 has reached its final day. Thank you so much to everyone who followed along to the end.

Yesterday wrapped up the deep dive into new features and theorems, so today I want to trace **the walls I hit, what I tore down, and how I got past them** across 2026 (roughly eight months since the current repository began).

Looking back, this year was anything but a straight road. It started with a naive "mystery theory," ran into hundreds of grueling proof loops, stalled in front of a 600,000-line Rust monolith, and eventually forced me to rewrite the entire mathematical text from scratch. Yet every time I hit a wall, choosing to rebuild the foundation rather than patch around it carried the project somewhere I never could have imagined a year ago.

![2026 Adventure Map: From the starting village of naive mystery theory, across the Cape of Good Hope and an 8,000m Himalayan peak, through a 600k-line fortress wall, to the winter dawn of SHIGURE](../assets/archsig_advent_day14_journey.png)

---

## 1. The Naive "Mystery Theory" Era

The opening question has never changed:

**In an era when AI generates code faster than humans can read it, can we reason about architectural soundness and software evolution by calculation rather than gut feeling and review taste?**

When I launched the current repository in April 2026—already putting the **Lean 4** theorem prover at the center from day one—what I was writing looked, in hindsight, like a very naive "mystery theory." I called SOLID and Layered Architecture an "Architectural Zero-Curvature Theorem," tallied cyclic dependencies and layer violations as finite metrics, and compared software development to a physical "field dynamics."

I knew what I wanted to say, yet the tools could not carry it. Stacking dependency graphs and metrics never escaped being a repackaged linter or static analyzer. Translating familiar design principles into fancier words reached neither real codebases nor real mathematics. The very first wall I hit was **the wall of plausible-sounding metaphor**.

---

## 2. Organizing Everything Around Atom and Law

The first real breakthrough came in late May 2026.

I stopped treating codebases directly as files, functions, and dependency graphs, and reorganized the entire theory around two primitives: **Atom** (an observed architectural fact) and **Law** (a design rule).

- **Law**: Any property you want to preserve—business specifications, architectural conventions, migration invariants—written on the same footing.
- **Atom**: A minimal, typed fact observed from source code in order to check those Laws.

The moment I flipped the order from *"analyze the whole codebase first"* to ***"decide which Laws you want to preserve first, then observe the Atoms needed to check them,"*** the landscape shifted.

The framework broke free from any single programming language or framework, and functional requirements and architectural rules finally lived on the same foundation. For the first time, the early "mystery theory" had a clear spine.

---

## 3. Stepping Into Real Algebraic Geometry

Once the spine was in place, the next question became unavoidable: *what kind of object is a Law?*

If a Law is merely a predicate (pass or fail), you end up with another rule checker. The moment you treat a **Law as an equation**, however, an architecture becomes a **geometric space**—the space of solutions to a system of equations.

At that point, I stopped borrowing mathematical vocabulary as metaphor and committed to real **algebraic geometry**. Backed by **Lean 4**, which I had been using from the start, I imposed three strict rules on myself:

- Never call a restatement of definitions a theorem.
- When a proof refuses to go through, question the assumptions and definitions instead of fudging the statement.
- Never hide a counterexample or impossibility proof. Failure is not an embarrassment—it is a valuable clue that reveals the **terrain** of the problem.

Those rules made life miserable over and over again throughout the year. They were also the only guardrail that kept the project from sliding back into a "mystery theory."

---

## 4. Discovering SAGA — The Cape of Good Hope After 352 Loops

The first major milestone after stepping into algebraic geometry was the **SAGA Theorem**.

Software engineering is full of situations where every individual module passes code review, yet the system as a whole is broken. The SAGA Theorem formalized this local-versus-global discrepancy as cohomology `H^1`—measuring how much local mismatch survives a closed loop without canceling out—and proved in Lean 4 that the obstruction measured in the language of repairs coincides with the Čech cohomology measured in the language of equations.

Getting that proof was brutal. The SAGA Theorem was the product of **352 iterations of loop engineering**. For **347** of those iterations, the loop bounced off impossibility walls saying *"this cannot be proved in your current vocabulary."* Only in the final **5** iterations, when I switched vocabulary to treat **Laws as equations rather than predicates**, did the bedrock finally crack.

Then came July, and the question that mattered most: *does a structure satisfying these theorem premises actually exist in real-world code?* I ran a full observation and SAGA diagnosis on an external microservice benchmark whose authors knew nothing about my theory (`train-ticket`, 42 Java services).

Across three services—order, inside-payment, and cancel—every service obeyed its own currency rules completely, yet **a sub-cent rounding remainder vanished on refunds without being booked anywhere in the system**.

The bug itself was a humble fraction of a cent, yet its meaning was decisive: the mathematical sea actually connected to the sea of real source code. I called that moment *"the Cape of Good Hope of SAGA"* and published the first paper at the end of July ([SAGA paper / arXiv:2608.21458](https://arxiv.org/abs/2608.21458)).

---

## 5. Five Weeks on Annapurna and Systematizing in *Rising Sea*

After rounding that cape, August 2026 brought what I later called the *"Battle of Annapurna."* The ups and downs were so grueling that I named it after an 8,000-meter Himalayan peak.

The question was how much of a diagnosis or repair survives when you change granularity, shift viewpoint, or swap out the underlying assumptions. Running alongside AI verification loops for **five weeks**, I proved **16 theorems** and **refuted 2 claims**.

Those refutations reshaped the entire project:

- Two candidate changes can share identical test results, identical metrics, and identical observed values—yet one preserves global consistency while the other breaks it (**observation alone cannot separate consistent changes from inconsistent ones**).
- Even when a normalization factor is completely invisible to observation, it can break the invertibility of comparisons and refuse to be removed uniformly across the system.

Precisely because the proofs did not go as hoped, I was able to draw a theorem-backed boundary between **what can be measured and what is provably beyond measurement**.

In September, I pulled the definitions, theorems, and refutations from SAGA, Atlas (the theorem governing when coarsening a view preserves diagnosis), and Annapurna into a 285-page foundational monograph: ***Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction*** ([Rising Sea paper / arXiv:2609.27638](https://arxiv.org/abs/2609.27638)).

The system was finally cohesive. Still, even while writing that paper, another idea was quietly simmering in the back of my mind: *instead of only measuring obstructions on a fixed model, could I bring in schemes and stacks—the true heart of modern algebraic geometry—and rebuild the entire space from the ground up?* That idea would later become **SHIGURE**. At the time, though, I still thought I would not have to go that far.

---

## 6. The Biggest Wall: The ArchSig v0.6.0 Setback and the Leap to SHIGURE

With the *Rising Sea* paper finished, I went into autumn determined to ship **ArchSig v0.6.0** as a practical tool. That is where I hit the hardest wall of the entire year.

Building ArchSig v0.6.0 stalled badly:

1. I first handed the *Rising Sea* specification to **Claude Opus 5.5** to implement, but the architecture refused to gel and had to be **torn down**.
2. Next, I turned to **Codex GPT 6.1 Sol** and managed to wrestle it into a working build—only to end up with a **600,000+ line Rust monolith**. It was slow, memory-hungry, and painfully sluggish.
3. Even after pushing through to benchmark it on real open-source projects, the verdict was harsh: **I could not demonstrate a clear advantage over existing static analyzers, TLA+, or Alloy.**

That was the lowest point of the year. A 285-page paper, dozens of Lean theorems, over 600,000 lines of Rust—and still not clearly better than existing tools.

Had I tried to escape by tuning code or piling on patches, the project probably would have ended there. Instead, I made the biggest decision of the year:

**Bring in the SHIGURE idea I had been holding back, and rewrite the mathematical text from scratch.**

Up through *Rising Sea*, AAT was fundamentally a theory for measuring obstructions on a fixed model or comparison. What real engineering actually demands is the **entire space of admissible designs and repairs**, **sensitivity to small next-step changes (infinitesimal deformations)**, and **gluing designs across equivalent representations without losing symmetry**.

So I rebuilt the mathematical text nearly from a blank slate, introducing **schemes** and **stacks** not as metaphors but as full mathematical foundations. Formalizing the new mathematical text in Lean 4 (all 7 parts, 221 theorems) took another full **month**, finishing just yesterday on December 23.

The result? **It transformed everything.**

Once the mathematical foundation clicked into a single clean structure, the implementation shook off its sprawling ad-hoc weight and emerged as the **SHIGURE engine**—a fast, **pure-Rust single binary with zero external solvers**.

- On December 12, I released **ArchSig v0.6.0**.
- I published the **SHIGURE paper** ([arXiv:2612.22869](https://arxiv.org/abs/2612.22869)), showing on Ethereum's **Geth** and cross-domain models that *geometric structure—not individual answers—connects the stages of development*.
- Across these 14 days of the Advent Calendar, I walked through design, implementation, test optimization (a 7.56x speedup on Geth diagnostic block execution), specification changes, multi-PR merges, legacy codebases, and TLA+ integration—all powered by **a single Law**. And on Day 12 (**ArchSig Cup**), without changing a single line of ArchSig's code, the same engine solved **stage magic and music composition**.

When 600,000 lines of code failed to beat existing tools, rewriting the mathematics from scratch—instead of patching the code—made the tool dramatically leaner and powerful enough to do magic tricks and compose music. Autumn and winter gave me a firsthand lesson in Grothendieck's *"rising sea."*

---

## 7. 2026 by the Numbers

It has been exactly eight months since the repository's first commit on April 25. Seeing the numbers lined up together still surprises me:

- **Repository**: Over 15,200 commits and 8,490+ pull requests
- **Three published preprints**:
  - SAGA paper ([arXiv:2608.21458](https://arxiv.org/abs/2608.21458))
  - Rising Sea foundational paper ([arXiv:2609.27638](https://arxiv.org/abs/2609.27638))
  - SHIGURE paper ([arXiv:2612.22869](https://arxiv.org/abs/2612.22869))
- **Lean 4 formalization**: Roughly **1.97 million lines** across 13,927 files (~1.26 million lines in the core theory and ~700,000 lines in research and exploration proofs). The latest SHIGURE mathematical text (all 7 parts, 221 theorems, ~1.10 million lines) completed full machine verification on December 23.
- **Tooling**: ArchSig v0.6.0 released (pure-Rust single binary, unified DSL, 16 commands, 6 bundled AI agent SKILLs)
- **Advent Calendar 2026**: All 14 days (Dec 12–25) completed

---

## 8. Looking Ahead to 2027 — Retiring SFT and Folding Evolution Into AAT and ArchSig

To close, here is a glimpse of the next horizon already taking shape.

Following the v0.6.0 release, I have already made two major architectural decisions for the project itself:

1. **Retire SFT (Software Field Theory) as a separate framework and fold "software evolution" directly into the internal geometry of AAT (SHIGURE v2).**
2. **Retire FieldSig (the planned SFT measurement tool) and unify everything—from spatial verification and repair to temporal evolution analysis—into a single binary: ArchSig v0.7.0.**

Early on, I imagined static structure belonging to AAT and temporal evolution belonging to SFT. After gaining schemes and stacks in SHIGURE—and stress-testing the released ArchSig v0.6.0 across six major open-source projects (Medusa, OpenFGA, RQ, Axum, Hono, and HashiCorp Raft), cross-domain experiments, and ArchSig's own codebase—my perspective changed.

Cascading specification changes, technical debt and structural rigidity, refactoring return on investment, and multi-agent merge conflicts do not need a bolted-on second theory. **They all live on the same moduli geometry and can be handled by one theory and one engine.**

Right now, the pure mathematical foundations of **SHIGURE v2** (moving into higher topos theory and derived algebraic geometry) are still in the design and paper-proof stage. I will share the concrete theorems and mechanics as Lean formalization and implementation take shape.

The vision is straightforward: **one theory and one engine supporting software continuously—from a 500-line weekend vibe-coding prototype, to 100-agent parallel AI development, to social infrastructure running for ten years—without ever having to switch tools.**

---

## Closing

What began this year as a naive "mystery theory" survived hundreds of proof loops, a 600,000-line setback, and ground-up rewrites to reach where it stands today.

AI has dramatically widened who can build software. Yet even when working code appears in seconds, the hard problems have not vanished: local correctness still breaks globally, and the ripple effects of change still hide until it is too late.

**A theory built to support the builders of a new era.**

Builders should never have to learn algebraic geometry to benefit from it. The mathematics holds up the structure behind the scenes, while the tool delivers concrete, verifiable evidence. With that horizon ahead, I am looking forward to hitting—and breaking through—new walls in 2027.

Thank you again for reading through all 14 days of the ArchSig Advent Calendar. If anything in this series sparked your curiosity, drop by the [ArchSig website](https://iroha1203.dev/archsig/) or the [GitHub repository](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2).

Merry Christmas, and see you in 2027!
