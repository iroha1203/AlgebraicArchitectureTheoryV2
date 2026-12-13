<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Research article (ArchSig Advent Calendar 2026 — Day 3: SHIGURE Engine Part 1 — Mathematics)
- Target audience: Software engineers, software architects, and developers interested in formal methods or computer algebra. No prior background in algebraic geometry (schemes, stacks, ideals, etc.) is assumed.
- Takeaways:
  1. How SHIGURE's mathematical foundations (signature, structure, Law as a sequent of positive formulas, structure-preserving morphisms, residual ideals, and representability) map rigorously onto software architecture.
  2. Why schemes and stacks are not metaphors, but the exact framework needed to compute repair spaces, integer obstructions, change resilience, multi-PR gluing, partial observation, and uniform finiteness on one unified footing.
  3. How each of these mathematical structures maps one-to-one onto concrete algorithms implemented in pure Rust (leading directly into Day 4).
-->

# SHIGURE Engine (Part 1): The Mathematics — Turning Software Architecture into Computable Geometry

*Why modern algebraic geometry—schemes, stacks, and ideals—turns design judgment into exact calculation.*

> **ArchSig Advent Calendar 2026 — Day 3**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**, its calculation engine, and practical workflows. Each article is written to stand on its own.

As AI coding agents write code faster than humans can read it, the hardest part of software engineering is shifting from "how to implement this" to **"whether we can change and merge code without breaking the specifications and design rules we care about."**

To turn that judgment from guesswork into deterministic **calculation**—where the same inputs always yield the same answer—I built **ArchSig** (v0.6.0), a language-agnostic CLI written in Rust. At its core sits the **SHIGURE Engine**, built on concepts from modern algebraic geometry: **schemes** and **stacks**.

Over today (Day 3) and tomorrow (Day 4), we will dissect the SHIGURE Engine as a two-part set: **the mathematics (Day 3)** and **the pure Rust architecture (Day 4)**.

Today's question is simple: **why choose modern algebraic geometry to compute software architecture?** You do not need any prior background in algebraic geometry. Starting from small, hand-computable examples in an RPG (reward splits, equipment slots, and multi-team feature merges), we will trace how everyday design problems become computable geometry.

---

## 1. Why a Pass/Fail Checker Is Not Enough

Most verification tools look at your current code and return a binary verdict: pass (○) or fail (×). That is useful, but the questions engineering teams actually struggle with lie one step further:

- When a rule is violated, **what are all the valid ways to fix it while keeping designated parts fixed?** (Repair space)
- When no fix seems to work, **why is it structurally impossible within the allowed scope?** (Obstruction & proof)
- Between two designs that both pass every current test, **which one will break under the next small requirement change?** (Change resilience)
- When multiple teams or PRs evolve parts of a system in parallel, **can their changes be merged without breaking global consistency?** (Gluing)
- Before reading an entire large codebase, **what is the minimal extra fact we need to observe to settle the verdict?** (Minimal observation)

Rather than tackling these five questions with disconnected heuristics, **SHIGURE**—the latest formulation of Algebraic Architecture Theory (AAT)—places all of them on a single mathematical foundation.

First, let us establish the minimal definitions (signature, model, Law, and morphism). Then we will use our RPG design example to see how each of the five questions turns into concrete geometry.

---

## 2. Mathematical Foundations of SHIGURE: Signature, Model, Law, and Morphism

Before introducing schemes and stacks, here are the four core definitions that map software design onto mathematics.

### (1) Signature $\Sigma$ and Structure $A$ (Vocabulary and Implementation)

First, we declare what kinds of entities, operations, relations, and quantities exist. This vocabulary is a **signature** $\Sigma$, consisting of a set of types (sorts $S$) and four families of declarations:

1. **Total operations** $f : (s_1, \dots, s_n) \to t$ (defined on all inputs)
2. **Partial operations** $p : (s_1, \dots, s_n) \rightharpoonup t$ (defined only on inputs satisfying a guard or precondition)
3. **Relations** $r \subseteq (s_1, \dots, s_n)$ (structural constraints or dependencies)
4. **Quantities** $q : (s_1, \dots, s_n) \to v$ (observed values such as reward points or costs, landing in a value sort $v$)

Assigning a concrete set (carrier) $X_s(A)$ to each sort $s \in S$, a map to each total operation and quantity, a domain $D_p^A$ and partial map $p_A : D_p^A \to X_t(A)$ to each partial operation, and a subset $r_A$ to each relation yields a **structure** $A$. In engineering terms, the signature corresponds to the schema (`*.atoms`), and a structure corresponds to a concrete implementation or architectural snapshot.

### (2) Mathematical Definition of a Law and a Model

Next, we formalize the properties we want to preserve (**Law**). In SHIGURE, formulas built from equalities, relations, operation graphs, truth constants ($\top, \bot$), conjunction ($\wedge$), disjunction ($\vee$), and existential quantification ($\exists$) are called **positive formulas**.

A **Law** $\ell$ is defined over a finite typed variable context $\Gamma_\ell$ as a pair of positive formulas—an input precondition $\iota_\ell$ and a required conclusion $\chi_\ell$—written as a **sequent**:

$$
\iota_\ell \ \vdash_{\Gamma_\ell}\ \chi_\ell
$$

In a structure $A$, let $I_\ell^A = \{ \gamma \in X_{\Gamma_\ell}(A) \mid A \models \iota_\ell(\gamma) \}$ be the set of inputs satisfying the precondition. Structure $A$ satisfies Law $\ell$ ($A \models \ell$) if and only if every such input satisfies the conclusion:

$$
A \models \ell \quad\Longleftrightarrow\quad \forall \gamma \in I_\ell^A,\ A \models \chi_\ell(\gamma)
$$

Unconditional equational laws simply set $\iota_\ell = \top$, writing $\top \vdash_{\Gamma} t = t'$. State-update laws (such as a lens law $g(p(a, v)) = v$) and reward conservation laws all share this exact form.

A **theory** $\mathbb{T}$ is a signature $\Sigma$ paired with a family of required Laws, and a **model** of $\mathbb{T}$ is any structure $A$ that satisfies all required Laws.

### (3) Structure-Preserving Morphisms $h : A \to B$ (Changes and Preserved Observations)

Refactoring or comparing two designs is modeled as a **structure-preserving morphism** $h : A \to B$: a family of maps $h_s : X_s(A) \to X_s(B)$ (one per sort) that preserves all operations, quantities, relations, and domains of partial operations. For total operations $f$ and partial operations $p$:

$$
h_t\bigl(f_A(\boldsymbol{a})\bigr) = f_B\bigl(h_{\boldsymbol{s}}(\boldsymbol{a})\bigr), \qquad
\boldsymbol{a} \in D_p^A \implies h_{\boldsymbol{s}}(\boldsymbol{a}) \in D_p^B \ \text{and}\ h_t\bigl(p_A(\boldsymbol{a})\bigr) = p_B\bigl(h_{\boldsymbol{s}}(\boldsymbol{a})\bigr)
$$

When a model carries a public observation (such as a public API $o_A : X_s(A) \to O$), requiring $o_B \circ h_s = o_A$ precisely captures changes that preserve external behavior. Models and structure-preserving morphisms form the **semantic category** $\mathcal{A}_{\mathbb{T}}$.

### (4) Residuals and Representability (How a Scheme Emerges from Laws)

For an equational Law $\ell = (\iota_\ell \vdash_{\Gamma_\ell} t = t')$ whose value sort carries a commutative ring (supporting addition, subtraction, and multiplication), we define its **residual** as the difference of both sides:

$$
\rho_{\ell, A}(\gamma) = \mathrm{ev}_A(t, \gamma) - \mathrm{ev}_A(t', \gamma)
$$

Satisfying the Law is equivalent to having $\rho_{\ell, A}(\gamma) = 0$ on all valid inputs $\gamma$.

Now fix the state structure $S$, assign a formal variable to each quantity $q_j$ to form a polynomial ring $A_S$, and take the **ideal** $I_S = (\rho_\ell(\gamma))$ generated by all required residuals. Then, for *every* commutative coefficient ring ($k$-algebra) $R$, the set $\mathrm{QMod}_S(R)$ of all quantity models over $R$ satisfying the required Laws is in natural bijection with morphisms into the affine scheme $M_S = \mathrm{Spec}(A_S / I_S)$ (**representability**):

$$
\mathrm{QMod}_S(R) \ \cong\ \mathrm{Hom}_{k\text{-}\mathrm{Alg}}(A_S / I_S,\, R) \ \cong\ \mathrm{Hom}_k(\mathrm{Spec}\,R,\, M_S)
$$

This equation is the beating heart of SHIGURE. Simply by declaring Laws, **one single geometric object $M_S$ captures every valid realization across every number system $R$**—rationals $\mathbb{Q}$, integers $\mathbb{Z}$, finite fields $\mathbb{F}_p$, and even the ring of infinitesimal perturbations $k[\varepsilon]/(\varepsilon^2)$ we will meet shortly.

---

## 3. A Concrete Example: Solution Spaces (Schemes) and Proofs of Contradiction

Let us see how the definitions in Section 2 turn into concrete calculation. The key shift is moving **from testing (sampling a few points) to schemes (grasping the entire solution space)**.

Conventional tests sample a handful of inputs from an infinite space. A scheme $M_S = \mathrm{Spec}(A_S / I_S)$ captures **the entire space of valid implementations and repairs** using finitely many polynomials.

### Extracting a Repair Space via Residual Ideals

Consider an RPG quest reward split. A total quest budget $B$ is divided among vanguard share $x$, rearguard share $y$, and bonus pool $z$, governed by two equational Laws:

1. Shares sum to the total budget: $x + y + z = B$
2. The vanguard receives twice the rearguard's share: $x = 2y$

Their residuals are:

$$
f_1 = x + y + z - B, \qquad f_2 = x - 2y
$$

Forming the **ideal** $I = (f_1, f_2)$ (in software verification terms, the set of all algebraic consequences implied by the design rules) and taking the quotient ring $A / I$ gives the affine scheme $\mathrm{Spec}(A / I)$. In practice, this gives us two things immediately:

- **From checking a point to computing a family of repairs**: Fixing $B = 100$ while leaving $y$ free immediately yields the entire 1-parameter repair family $x = 2y$, $z = 100 - 3y$.
- **Adding constraints enlarges the ideal**: Adding "fix the bonus pool to $z = 10$" simply adds $z - 10$ to $I$, narrowing the space to the unique solution $(x, y, z) = (60, 30, 10)$.

### Proving Impossibility by Constructing $1 = 0$

Even more valuable is what happens when **no fix exists**.

Suppose another team adds two more constraints on top of $f_1 = x + y + z - 100$:

- $g_1 = x + y - 90 = 0$ (vanguard + rearguard must equal 90)
- $g_2 = z - 20 = 0$ (bonus pool must equal 20)

Intuitively, $90 + 20 = 110 \neq 100$. In the language of ideals, this contradiction appears as an explicit polynomial combination producing the constant $1$:

$$
\frac{1}{10}\,f_1 - \frac{1}{10}\,g_1 - \frac{1}{10}\,g_2
= \frac{1}{10}\bigl((x+y+z-100) - (x+y-90) - (z-20)\bigr)
= 1
$$

If every rule holds ($f_1 = g_1 = g_2 = 0$), the left-hand side must be $0$, forcing $0 = 1$.

The weight vector $(1/10,\,-1/10,\,-1/10)$—known as the **cofactors**—is a machine-checkable certificate showing *exactly which design rules collided and how*. Instead of returning an opaque "no solution found," ideal computation returns an independently verifiable proof of contradiction.

---

## 4. Solvable Over Rationals, Impossible Over Integers (Coefficient Rings & Integer Obstructions)

Software engineering constantly collides with a distinction that continuous approximations gloss over: **whether a value may be a fraction ($\mathbb{Q}$) or must be an integer ($\mathbb{Z}$)**.

In the same RPG, consider equipment skill slots. Suppose a player equips $a$ heavy skills and $b$ support skills, each consuming 2 slots:

- **Case 1 (total budget = 6)**: $2a + 2b = 6$. Dividing by 2 gives $a + b = 3$, yielding an infinite family of integer solutions $(a, b) = (3 - k, k)$ for any integer $k$.
- **Case 2 (total budget = 5)**: $2a + 2b = 5$. Over the **rationals ($\mathbb{Q}$)**, solutions abound—for instance, $(a, b) = (1, 3/2)$.

But players cannot equip "1.5 support skills." Yet continuous optimizers and intuitive LLM suggestions routinely slip past integer walls by proposing "close enough" values or rounding.

Over the **integers ($\mathbb{Z}$)**, $2a + 2b$ is always even, so it can never equal the odd number $5$. Reducing modulo $2$ immediately gives $0 \equiv 1 \pmod 2$, proving an **integer obstruction**. The geometry over $\mathbb{Z}$ is fundamentally different from the geometry over $\mathbb{Q}$.

Because of the representability equation $\mathrm{QMod}_S(R) \cong \mathrm{Hom}(\mathrm{Spec}\,R, M_S)$ from Section 2, a scheme lets us keep the exact same equations ($A/I$) and simply switch the coefficient ring $R$ between $\mathbb{Q}$, $\mathbb{Z}$, and $\mathbb{F}_p$.

In real systems with dozens of coupled constraints, parity mismatches are invisible to the naked eye. The SHIGURE Engine converts integer linear systems into **Smith Normal Form (SNF)**—a standard diagonalization using only invertible integer transformations—which decouples the system into independent divisibility checks $d_i \mid b'_i$. When solutions exist, SNF returns a particular solution plus all integer degrees of freedom with zero floating-point rounding. When a system is solvable over $\mathbb{Q}$ but blocked over $\mathbb{Z}$, the engine drops into local prime-power tests $\mathbb{Z}/p^\alpha\mathbb{Z}$ to produce a verifiable obstruction witness pinpointing the exact prime modulus that failed.

---

## 5. Passes Today, Breaks Tomorrow (Nilpotent Directions and Singularities)

Why use **schemes** rather than ordinary sets of solutions (classical algebraic varieties)? One decisive reason is **distinguishing current correctness from resilience to the next small requirement change**.

### Two Designs That No Current Test Can Tell Apart

Compare two candidate designs that adjust an internal tuning parameter $x$ in response to a difficulty offset $t$:

- **Design A**: $x - t = 0$
- **Design B**: $x^2 - t = 0$

In the current release, the difficulty offset is $t = 0$. Plugging in $t = 0$ gives:

- Design A: $x = 0$
- Design B: $x^2 = 0$

If you only look at the *set of solutions* over ordinary numbers, both Design A and Design B collapse to the exact same single point **$x = 0$**. You could write a hundred tests against today's spec and never observe a single behavioral difference between them.

### Probing with an Infinitesimal Requirement Change $\varepsilon$

Now imagine a small requirement tweak arriving in the next sprint. Plug in the **ring of dual numbers** $R = k[\varepsilon]/(\varepsilon^2)$—a number system where $\varepsilon^2 = 0$ discards second-order terms so we can inspect pure first-order change—and nudge the requirement to $t = \varepsilon$:

- **Design A** ($x - \varepsilon = 0$): Setting $x = \varepsilon$ satisfies the equation cleanly at first order. Geometrically, $(0, 0)$ is a **smooth point**.
- **Design B** ($x^2 - \varepsilon = 0$): For *any* first-order adjustment $x = c\varepsilon$, we get $(c\varepsilon)^2 - \varepsilon = c^2\varepsilon^2 - \varepsilon = -\varepsilon \neq 0$. No first-order lift exists. Geometrically, $(0, 0)$ is a **singular point** (a first-order lifting obstruction).

![Smooth vs. Singular Designs Under Schemes: identical at t = 0, but Design A follows t = ε while Design B hits a first-order obstruction](../assets/archsig_advent_day03_smooth_vs_singular_en.png)

Because a scheme retains the quotient ring $A/I$ rather than throwing away the algebra to keep only point sets, it preserves **nilpotent directions** (like the difference between $x = 0$ and $x^2 = 0$).

That familiar engineering intuition—"it passes all tests today, yet the moment requirements move an inch the whole architecture fractures"—becomes a computable property: smoothness versus singularity, and lifting obstructions measured via first-order (Jacobian) linearization.

The same deformation machinery extends to **multi-change interference**: two PRs that each lift cleanly on their own can collide via second- or third-order mixed obstructions when combined.

---

## 6. Merging Without Destroying Symmetry (Stacks and Gluing Obstructions)

Real software is rarely built by one module alone. Multiple teams and PRs evolve overlapping parts of a system in parallel and merge at shared interfaces.

### Collapsing Isomorphic Designs Destroys Orientation

Suppose a module has two interchangeable buff slots (Slot 1 and Slot 2). Swapping them yields a structure that is isomorphic to itself (connected by an invertible structure-preserving morphism)—an **automorphism (symmetry)**.

If you naively collapse all isomorphic designs into a single point (forming a plain quotient set), disaster strikes at merge time. When the Combat team and the Event team glue their modules across a shared interface, **the information about *which* slot mapped to *which* (the isomorphism itself) has been thrown away**.

The mathematical structure built specifically to solve this is a **quotient stack** $[X / G]$:

- A plain quotient set crushes isomorphic objects into one point and discards symmetries.
- A **quotient stack** $[X / G]$ keeps objects *together with* the symmetries (isomorphisms) between them as a groupoid.

### Pairwise Green, Globally Broken

The power of stacks and local-to-global gluing shines brightest when **three or more modules** interact.

Imagine three teams—**Combat**, **Event**, and **UI**—each modifying a shared status contract:

- Combat ↔ Event boundary check: **OK**
- Event ↔ UI boundary check: **OK**
- UI ↔ Combat boundary check: **OK**

Yet when you compose all three boundary transitions around the loop, **Slot 1 and Slot 2 come back flipped**. Like Escher's Penrose stairs, every pairwise connection looks valid in isolation, yet no single global model can glue all three together.

![Three-Team Gluing Obstruction (Cocycle / Holonomy): every pairwise boundary passes, yet composing around the loop flips Slot 1 and Slot 2](../assets/archsig_advent_day03_cocycle_triangle_en.png)

SHIGURE builds a **Čech cochain complex** from pairwise and triple patch overlaps. It computes local-to-global mismatches as **cohomology** and around-the-loop symmetry twists as **holonomy**. The classic engineering nightmare—"every PR was green in isolation, and main broke on merge"—is captured directly as a gluing obstruction.

---

## 7. Deciding Without Reading Everything, and Bounding Infinite Sequences

Finally, three mathematical pillars make the SHIGURE Engine practical on real-world codebases.

### Pillar A: Partial Observation Without Guessing (Three-Valued Logic & Quantifier Hierarchy)

Reading every line of a large codebase before checking a single rule is unrealistic. ArchSig computes even while slots remain unobserved (`missing`), and it strictly refuses to conflate "unobserved" with `0` or `false`.

Partial evaluation uses **strong Kleene three-valued logic** (true, false, unknown) together with a four-level quantifier hierarchy over all possible completions of the missing slots (whether *some* completion has a fix, *every* completion has a fix, or *one single fix* works across all completions). This cleanly separates cases already refuted by known facts (`refuted`) from genuinely open cases (`undetermined`), and in the latter case computes the **minimal set of additional slots to inspect** (minimal hitting sets) to settle the answer.

### Pillar B: Proving All Operation Sequences Safe in Finite Steps (Maximal Safe Scheme)

In stateful systems—such as acquiring, spending, and upgrading items—we often want to know whether *any* sequence of operations of *any* length can ever violate an invariant. Because there are infinitely many sequences, naive enumeration never terminates.

Here, the **Noetherian property** of polynomial rings (Hilbert's Basis Theorem: every ascending chain of ideals stabilizes in finitely many steps) does the heavy lifting.

Starting from the invariant ideal $I_0$, the engine pulls the equations back one step through every allowed operation to form $I_1$, then $I_2$, and so on:

$$
I_0 \subseteq I_1 \subseteq I_2 \subseteq \dots \subseteq I_{m_0} = I_{m_0 + 1}
$$

![Pullback Ascending Chain and Maximal Safe Scheme: Noetherian stabilization proves safety for all operation sequences at finite word length m₀](../assets/archsig_advent_day03_safe_scheme_chain_en.png)

Try it by hand on an invariant $I_0 = (x - y)$ requiring displayed attack $x$ to equal actual attack $y$:

- **Safe operation**: $T(x, y) = (2x,\, x + y)$. Pulling $x - y$ back gives $2x - (x + y) = x - y \in I_0$. The chain stabilizes at **$m_0 = 0$**—proving that if $x = y$ initially, repeating $T$ a million times can never break the invariant.
- **Broken operation**: $T(x, y) = (x + 1,\, y + 2)$. Pulling back adds $(x + 1) - (y + 2) = x - y - 1$. Subtracting gives $(x - y) - (x - y - 1) = 1$, collapsing the ideal to the whole ring and proving immediately that *no* initial state survives even one step.

For unguarded polynomial operations (and piecewise polynomial operations with finite control states), stabilization is guaranteed at a finite word length $m_0$, yielding the **maximal safe scheme** of all safe initial states. When operations contain general numeric guards (like `if hp > 10`), uniform finiteness does not hold in general; the engine refuses to approximate, returns `undetermined`, and hands off automatically to **TLA+ (TLC)** for bounded model checking.

### Pillar C: Recovering Minimal Models from Traces (Hankel Realization)

For legacy components or black-box services whose internals are hard to read directly, SHIGURE also supports **minimal linear realization from finite input/output trace tables** via Hankel matrices. When the state dimension is at most $N$, traces up to length $2N - 1$ suffice to recover reachability, observability, a minimal state-space realization, and the shortest separating operation sequence between two differing implementations.

---

## Summary: From Mathematics to Concrete Algorithms

None of these structures are "algebraic-geometry-inspired metaphors." Every one of them maps one-to-one onto a concrete algorithm running in pure Rust with zero external solvers:

| Engineering Question | SHIGURE Mathematical Structure | Core Engine Algorithms |
| --- | --- | --- |
| What are all valid repairs / why is it impossible? | Residual ideals & affine schemes $\mathrm{Spec}(A/I)$ | Cofactor-tracking Gröbner bases, rational halfspace elimination |
| Is it solvable over integers, not just rationals? | Base change ($\mathbb{Q} \to \mathbb{Z}$) & integer obstructions | Smith Normal Form (SNF), prime-power $\mathbb{Z}/p^\alpha\mathbb{Z}$ local tests |
| Will it survive the next small requirement change? | Nilpotent directions ($k[\varepsilon]/(\varepsilon^2)$), smoothness & singularities | Jacobian first-order lift checks, syzygies, higher-order deformation tests |
| Can multiple teams/PRs merge cleanly? | Quotient stacks $[X/G]$ & local-to-global gluing | Čech cochain complexes, cohomology, holonomy, tree-decomposition merge |
| Can we decide without reading all code / check all operation sequences? | Strong Kleene 3-valued logic, 4-level quantifiers, Noetherian stabilization, Hankel realization | Partial evaluation, minimal hitting sets, pullback ideal chains, minimal linear realization |

The correctness of these general theorems is not re-proved per project; the underlying theory is formalized and verified in **Lean 4**, separating the proof layer (Lean 4) from the reusable execution layer (the Rust SHIGURE Engine).

So how do you actually implement this entire algebraic-geometry calculation kernel as a **single pure-Rust binary with zero external solvers**, while ensuring it never blows up, never lies, and always checks its own answers?

Tomorrow on **Day 4 — "SHIGURE Engine (Part 2): The Pure Rust Architecture"**, we will open the hood and walk through the architecture and engineering trade-offs.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
