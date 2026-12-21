<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Research article (Deep walkthrough of the newly published SHIGURE paper, arXiv:2612.22869)
- Target audience: Software engineers who want to understand the actual theorems and empirical evidence behind ArchSig, formal-methods / software-engineering researchers and students, and readers wanting a deep yet accessible roadmap before reading the full paper.
- Takeaways:
  1. Core thesis: what connects stages of software development is not an individual answer from a prior stage, but the geometric structure supporting that answer.
  2. Chapter 4 Ariadne in depth: repair cohomology (H^0, H^1, H^2), infeasibility-certificate duality (Theorem 4.7), and the conservation law of frozen freedom (Theorem 4.11) with concrete Geth numbers (2 = 1 + 0 + 1).
  3. Chapter 6 test-design inverse problem (ternary lower bound (3^n-1)/2 vs. binary 2^n-1 + full reconstruction from 1 entry-balance probe) and Chapter 7 evaluation (both wins and honest negative results on local elimination).
  4. Part III (Chapters 8–10) mathematical bridges: even-clock half-turn compression, 4-mixer Tor_1, two-rod nilpotent ideal (x, y^2) and second-order obstruction short exact sequence, circular-stage holonomy brought back to Geth edit history (Theta(n^2) -> Theta(n^3) -> exponential).
  5. Clear evidence distinctions (Lean 6 files / 40 declarations, paper proofs, ArchSig v0.6.0 runs) and future directions toward derived algebraic geometry and higher topos theory (HTT).
-->

# [New Paper Guide] Inside the SHIGURE Paper: Connecting Software Architecture Analysis and Evolution in One Geometry

*A deep walkthrough of our newly published preprint (arXiv:2612.22869 / Zenodo): Ariadne's freedom conservation law, ternary-to-binary test synthesis on Geth (EIP-4895), first Tor, second-order deformation obstructions, and edit-history complexity.*

> **ArchSig Advent Calendar 2026 — Day 13 (New Paper Walkthrough)**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0** and the theory behind it. Today we dive deep into our newly published **SHIGURE** paper ([arXiv:2612.22869](https://arxiv.org/abs/2612.22869) / [Zenodo DOI: 10.5281/zenodo.25205222](https://zenodo.org/records/25205222)). This guide stands on its own.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

![An open illuminated paper in a starry observatory from which rises a unified geometric polyhedron linked by four glowing cycle rings to a clockwork dial, cube, harmonic waves, and mechanical rods](../assets/archsig_advent_day13_cover.png)

In yesterday's Day 12 special (ArchSig Cup), the winning magic trick *"The Un-erasable Suit"* revealed a striking twist: asking ArchSig for a **repair** (how to restore a dark 5×5 panel) produced the exact **observation method** (where to read an un-erasable message) for the next question.

**When you solve one question about a system, how much of what you learned carries over to the next question?**

That is the central question of our newly published preprint:

- ***SHIGURE: Connecting Software Architecture Analysis and Evolution in One Geometry***
- **arXiv (`cs.SE`)**: https://arxiv.org/abs/2612.22869
- **Reproduction Package (Zenodo)**: https://zenodo.org/records/25205222 (DOI: `10.5281/zenodo.25205222`)

Below, we walk not only through the map of all three parts (10 chapters, 4 appendices), but also into the mechanics of its centerpiece theorems: **Ariadne's conservation law of frozen freedom**, **ternary-to-binary test synthesis**, **Tor₁ for cross-team constraints**, **second-order deformation obstructions**, and **history-testing complexity**.

---

## 1. The Core Thesis: Geometric Structure—Not Individual Answers—Connects the Lifecycle

In real software projects, stages keep breaking apart:

- Tests catch a failure, yet do not determine *where* or *how* to repair the code.
- Two changes pass unit tests separately, yet break consistency the moment they merge.
- A minor specification change forces teams to throw away earlier analysis and start over.

The paper's thesis is concise:

> **What connects stages of the development cycle is not an individual "answer" produced by an earlier stage, but the geometric structure that supported that answer.**

Tracking a real specification change in Ethereum's **Geth** (**EIP-4895**, beacon-chain withdrawals) across nine engineering questions confirmed this sharply:

- Directly reusing a prior stage's **raw answer** worked in only **1 out of 3,870** non-verification cases.
- Reusing a prior yes/no **feasibility verdict** failed in **70 out of 336** trials when conditions shifted.
- By contrast, preserving the underlying **geometric structure**—specifically **infeasibility certificates** (which sets of frozen locations block repair) and **reachable-direction images** (how each editable location moves requirements)—let us re-decide new permission scopes and requirement changes without re-solving from scratch (**64 / 64** permission-scope verdicts matched from just **8** certificates; **496 / 496** requirement-direction checks matched).

---

## 2. Roadmap: Three Parts, Ten Chapters, and Two Axes of Generality

The paper pushes along two orthogonal axes: **generality of questions** (holding one real codebase fixed and walking through the entire lifecycle) and **generality of subjects** (changing the domain to expose hidden assumptions).

```mermaid
flowchart LR
  P1["Part I (Ch. 1–2)<br/>One Geometry<br/>SHIGURE math & ArchSig"] --> P2["Part II (Ch. 3–7)<br/>Generality of Questions<br/>9 questions on Geth EIP-4895"]
  P2 --> P3["Part III (Ch. 8–10)<br/>Generality of Subjects<br/>Clocks, rhythms, mixers, linkages"]
  P3 -->|"Bring new questions back"| P2
```

| Part | Chapters | Central Question |
| --- | --- | --- |
| **Part I: One Geometry** | Ch. 1–2 | How do Laws define a geometric space of realizations, and what can ArchSig compute on it? |
| **Part II: One Subject, Many Questions** | Ch. 3–7 | On Geth's withdrawal processing, what carries over from diagnosis to repair, division of labor, migration, and test synthesis? |
| **Part III: Beyond One Subject and Question** | Ch. 8–10 | When we swap software for clocks, rhythms, cubes, mixers, and linkages, which laws survive and which assumptions break? |

Building on *Rising Sea* (`arXiv:2609.27638`, design comparison) and *SAGA* (`arXiv:2608.21458`, local-to-global repair consistency), SHIGURE turns the geometry into a computable workflow backed by **ArchSig v0.6.0**.

---

## 3. Part I (Chapters 1–2): Why Schemes and Stacks?

Instead of looking only at the single point representing today's code, SHIGURE treats all combinations of structure and quantities permitted by the vocabulary (**Atoms**) and rules (**Laws**) as one geometric space of **realizations**:

- **Schemes (geometry of quantities and deformation)**: Two mechanisms that look identical as a single solution point can still be distinguished by the ideal generated by their residual polynomials—revealing whether first-order adjustments exist or get obstructed at second order (vividly shown by the two-rod linkage in Chapter 10).
- **Stacks (geometry of structure and isomorphism)**: In Geth, adding withdrawals inside a shared routine (`C`) versus separately in block generation and re-execution (`GV`) produces identical final balances. Stacks distinguish mere coordinate re-identifications (isomorphisms) from genuinely distinct designs depending on which intermediate coordinates are fixed.

On this space, an **observation** slices candidates into an observation fiber (all realizations yielding the same readout), while **allowed edits** define reachable repairs. **Proposition 1.15** gives the exact bridge:

> **Even without uniquely identifying the implementation, an observation suffices to prescribe a repair if and only if there exists a valid edit that works for *every* candidate matching that observation.**

Reversing that arrow lets us synthesize test inputs guaranteed to decide minimal repairs.

---

## 4. Part II, First Half (Chapters 3–5): Ariadne's Cohomology & Conservation of Frozen Freedom

Part II follows Geth's EIP-4895 withdrawal change across nine developer questions (**Q1–Q9**). The theoretical centerpiece of the first half is **Ariadne** in Chapter 4.

### Classifying Existence, Distinctness, and Symmetry via Three Cohomology Spaces (Theorem 4.4)

Organize intermediate-state coordinate shifts (0-cochains `C_M⁰`), per-location code edits (1-cochains `C_M¹`), and per-requirement residuals (2-cochains `C²`) into a cochain complex `C_M⁰ → C_M¹ → C²` (with differentials `d⁰` and `d¹`). Because mere coordinate shifts never alter requirement residuals (`d¹ d⁰ = 0`), three cohomology spaces answer three distinct engineering questions for any allowed edit scope `M`:

- **`H_M² = C² / d¹(C_M¹)` (Can we repair within `M`?)**: A repair exists if and only if the defect class `[δ]` vanishes in `H_M²`.
- **`H_M¹ = ker(d¹|_{C_M¹}) / d⁰(C_M⁰)` (How many genuinely distinct repairs exist?)**: Once a base repair is chosen, differences between repair isomorphism classes form a torsor over `H_M¹`.
- **`H_M⁰ = ker(d⁰)` (What symmetries leave a repair unchanged?)**: The automorphism group of each repair.

### Certificate Duality (Theorem 4.7) & the Conservation Law of Frozen Freedom (Theorem 4.11)

Two sharp theorems follow directly from this complex:

![Chapter 4 Ariadne diagram: Theorem 4.7 infeasibility-certificate duality for Geth and Theorem 4.11 conservation law of frozen freedom](../assets/archsig_advent_day13_ariadne_conservation_en.png)

1. **Theorem 4.7 (Recovering All Minimal Scopes from Infeasibility Certificates)**
   Compute once which sets of locations cannot be frozen simultaneously (infeasibility certificates). Then the **inclusion-minimal hitting sets** of those certificates are *exactly* the inclusion-minimal repair scopes. Solving just once per starting configuration on Geth (8 certificates total) predicted **all 64 / 64** permission-scope verdicts without re-solving (46 feasible, 18 infeasible).
2. **Theorem 4.11 (Conservation Law of Frozen Freedom)**
   Where do the degrees of freedom go when you forbid edits outside `M`? The paper proves an exact three-way conservation law:

$$
\dim(C^1 / C_{M}^1) = \underset{\text{lost re-IDs}}{\underbrace{\dim(C^0 / C_{M}^0)}} + \underset{\text{lost classes}}{\underbrace{(\dim H^1 - \dim H_{M}^1)}} + \underset{\text{new tests}}{\underbrace{m_{\mathrm{dec}}(M)}}
$$

For example, allowing only the shared routine `C` in Geth (freezing the 2 degrees `G` and `V`) evaluates to **`2 = 1 + 0 + 1`**: one degree is lost as coordinate re-identification freedom, zero as distinct repair classes, and **one rebounds directly as an extra linear measurement** (measuring `r − s`) needed to decide whether `C` alone can handle a requirement change `(r, s)`. Edit restrictions and extra test measurements obey a single conservation law.

---

## 5. Part II, Second Half (Chapters 6–7): Ternary-to-Binary Test Synthesis & Geth Evaluation

Chapter 6 reverses the arrow: **which withdrawal test amounts guarantee that a single block's final balance deltas prescribe the exact minimal edit?**

### Why Fault Counts and Minimal Edits Coincide at Ternary `(3^n - 1) / 2`

When each of `n` withdrawal items independently toggles its `C, G, V` switches (`8ⁿ` configurations) and each switch flip costs `1`, the two valid designs `C` and `GV` differ on all three switches. Every faulty item therefore has a unique closest valid design just 1 flip away (**Proposition 6.1**), collapsing the 8 configurations into the exact same 7 equivalence classes for both per-path addition counts `(u_i, w_i)` and minimal signed edits.

A two-item example shows why input amounts matter:
- With **`1, 2` Gwei**, a delta of `(2, 2)` conflates "item 1 missing" (1 edit) with "item 1 doubled + item 2 missing" (2 edits).
- With **`1, 3` Gwei**, those two cases separate into `(3, 3)` vs. `(2, 2)`, and every one of the 64 two-item configurations gets a unique minimal edit.

For general `n`, reading only final balance deltas `(Δ_G, Δ_V)` once on both paths, **the amount sequences that identify fault counts are identical to those that prescribe minimal signed edits—with exact minimum total `(3ⁿ − 1)/2` Gwei (`1, 3, 9, ..., 3ⁿ⁻¹`)** (**Theorem 6.2**, Lean-verified).

Then **Proposition 6.7** shows the leverage of one extra probe: adding **just a single entry-balance measurement** at the shared routine drops the minimum total from ternary `(3ⁿ − 1)/2` down to **binary `2ⁿ − 1` Gwei (`1, 2, 4, ..., 2ⁿ⁻¹`, ~328× smaller at `n = 16`)**—and upgrades the readout from minimal edits to **full reconstruction of every switch** (including `C` vs. `GV` on healthy items).

![Chapter 6 ternary-to-binary test synthesis and Part III three cross-domain geometries](../assets/archsig_advent_day13_ternary_and_part3_en.png)

### Chapter 7 Evaluation: Wins and Honest Negative Results

Chapter 7 evaluates both gains and an explicit negative result on Geth:

| Evaluation | Measured Result | Scope & Conditions |
| --- | --- | --- |
| **Whole-list diagnosis (Q2)** | **112 / 112** verdicts matched Geth runtime measurements (all 448 interval residuals = 0) | Separates 56 positive-withdrawal cases from 56 zero-withdrawal cases that cannot expose missing/double credits. |
| **Per-item fault-injection repair** | Across 136 fault configurations × 4 inputs, agreement with the reference EIP-4895 build rose from **54 / 544 → 544 / 544** (2 direct Go source edits also matched) | Evaluated on an instrumented Geth build against a known reference implementation (unknown real bugs are future work). |
| **Aggregated test speedup** | Packing 16 items into 1 diagnostic block sped up Geth test execution by **7.56×** (initial median ratio; ~7.35× on an independent rebuild) | Times Geth diagnostic block execution only; ArchSig solving/build time is outside the timer, and full CI impact is unmeasured. |
| **Local elimination runtime (negative result)** | On a 64-part linear system, local elimination cut re-eliminated rows from **128 → 2**, yet total wall-clock time was **slower** than full elimination (**2639.49 ms vs. 547.87 ms**) | Measured on an instrumented build; shows that fewer re-eliminated rows do not guarantee faster wall-clock time once split/merge overhead is counted. |

---

## 6. Part III (Chapters 8–10): Dropping Assumptions Across Three Geometries

In Chapter 6, fault counts and minimal edits coincided *only* thanks to assumptions specific to Geth's withdrawal model. Part III swaps domains to drop one assumption at a time—and brings the resulting questions back to Geth.

### 1. Chapter 8 (Observation & Identification): Even-Clock Half-Turns & Adaptive Ordering

- **One Clock (Theorems 8.3–8.5)**: On a modular clock that wraps around to zero, an `n`-button fault counter requires `3ⁿ` ticks for odd dials, but **an even dial compresses the minimum to `2 · 3ⁿ⁻¹`** (2/3 the size). At the half-turn, `+1` and `−1` collide at the antipodal point, discarding edit direction while preserving fault count. The paper enumerates all `n! · 4ⁿ⁻¹ · 3^{(n−1)(n−2)/2}` minimal even-clock designs.
- **Two Clocks (Theorem 8.7)**: Using a 7-tick and a 3-tick clock once each on 3 buttons (27 states), **all 9,261 fixed-in-advance plans fail**, whereas **adapting the second press to the first readout succeeds in `7 → 3` order** (and fails in reverse `3 → 7`). Observation order itself changes what is decidable.

### 2. Chapter 9 (Repair & Composition): Migration Islands & Four-Mixer Tor₁

- **Bell Cube (Theorem 9.3)**: When constraints must hold after every step and at most `w` locations may change at once, reachable differences form the subspace:

$$
K_{w} = \sum_{|M| \le w} (K \cap V_{M})
$$

  Solutions partition into islands `K / K_w`, and deciding reachability to any target requires at least `dim K − dim K_w` linear measurements.
- **Vanishing Orchestra (Theorem 9.8)**: Consider four mixers outputting `A+B, B+C, C+D, D+A`. Checking all 6 individual rule pairs at silence yields `Tor₁ = 0`. Yet grouping the first two (`A+B, B+C`) against the last two (`C+D, D+A`) forces `A = C` on both sides, revealing a nonzero **Tor₁ class represented by `A − C`**. Setting only the first output to `1` immediately causes a global conflict (`A − C = 1` vs. `A − C = 0`), which vanishes as soon as the fourth mixer is flipped to `D − A`.

### 3. Chapter 10 (Deformation & Possibility): Two-Rod Nilpotent Ideals, Holonomy & Geth History

- **Two Rods (Proposition 10.1, Theorem 10.2, Corollary 10.3)**: Two unit rods connect `(−1, 0)` and `(1+d, 0)` through a center joint `(x, y)`. With `d = 0`, the length residuals `f_L = (x+1)² + y² − 1` and `f_R = (x−1)² + y² − 1` generate the ideal **`(x, y²)`**. As a set of points, this is the single origin `(0, 0)`—indistinguishable from a pinned joint `(x, y)`. Yet the nilpotent coordinate ring `ℚ[y]/(y²)` preserves first-order upward motion `y = t`.
  Advancing to **second order** (`x = a t², d = b t²`) yields `2a + 1 = 0` and `2(b − a) + 1 = 0`: with the right anchor fixed (`b = 0`), the left rod demands `a = −1/2` while the right demands `a = +1/2`. Moving the right anchor (`b = −1`) resolves the obstruction for *all* higher orders. More generally, **Corollary 10.3** splits higher-order extension obstructions into per-part unfixable errors and cross-part agreement obstructions (`N*`) via a short exact sequence:

$$
0 \to N^{\ast} \to \operatorname{coker}(A) \to \bigoplus_{i} \operatorname{coker}(A_{i}) \to 0
$$

- **Circular-Stage Twins → Back to Geth History (Theorem 10.8 – Corollary 10.11)**: When twins on a backstage circle track a front needle `(x² − y², 2xy)`, two closed walks with identical visit counts (`ABCDABA` vs. `ABCBADA`) end with opposite twin swaps—decided solely by the parity of crossings across edge `AD`. On a general graph, answering post-hoc sign swaps requires exactly `e − v + 1` bits (independent cycle count, Theorem 10.8). Bringing this back to Geth's edit history shows that detecting whether double-crediting ever occurred from per-version final deltas drives minimum per-version test totals from **`Θ(n²)` → `Θ(n³)` → exponential** as per-step switch-flip width grows from **1 → 2 → unbounded** (Section 10.8).

---

## 7. Evidence Boundaries and Future Directions

The paper explicitly separates every claim by its level of evidence:

- **Lean formalization**: 6 files, 40 declarations covering core results such as Proposition 4.9 and Theorem 6.2 (full table and verification steps in Appendix A).
- **Paper proofs**: General theorems and counterexamples across all chapters (full Lean formalization of Part III is noted as future work).
- **ArchSig v0.6.0 & Geth runs**: All 12 Part III examples were solved using the unmodified ArchSig v0.6.0 release (only the Section 7.5 local-elimination timing benchmark used an instrumented build). All reproduction scripts live in the Zenodo archive and repository.

Looking ahead, Chapter 12 outlines three directions:

1. **Derived Algebraic Geometry & Higher Topos Theory (HTT)**: Unifying `Tor₁` constraint overlaps, higher-order deformation obstructions (cotangent complexes), and multi-stage descent.
2. **ArchSig Automation & Performance**: Folding auxiliary adaptive-testing and edit-selection helpers directly into ArchSig, and optimizing local elimination and large integer search.
3. **Broader OSS & Workflow Studies**: Extending beyond Geth/EIP-4895 to other codebases, unknown real-world bugs, and empirical evaluations of human + AI + ArchSig development workflows.

---

## Three Ways to Read the Paper & Tomorrow's Finale

The paper supports three entry points depending on your background:

- **Start from code & tooling**: Read Chapter 2 (Geth + ArchSig) and walk straight through Part II (Chapters 3–7).
- **Start from test-design inverse problems**: Read Chapter 6 (ternary lower bound), then jump to Chapter 8 (rhythms & clocks), Chapter 9 (staged migration), and Section 10.8 (history testing).
- **Start from the math**: Read Chapter 1 (foundations & Proposition 1.15), then Chapter 4 (Ariadne), Chapter 5 (composition), and Part III.

Tomorrow is **Day 14 (Dec 25 — Christmas Finale)**: **"[Finale Special] Looking Back on a Year of Algebraic Architecture Theory"**, reflecting on the journey from pure math sketches through *Rising Sea*, *SAGA*, *SHIGURE*, and the release of ArchSig v0.6.0. See you tomorrow for the grand finale!

---

- **SHIGURE Paper (arXiv)**: https://arxiv.org/abs/2612.22869
- **Reproduction Package (Zenodo)**: https://zenodo.org/records/25205222 (DOI: `10.5281/zenodo.25205222`)
- **Repository Home**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
