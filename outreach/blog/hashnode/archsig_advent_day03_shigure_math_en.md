<!--
Writing notes (docs/outreach/guideline.md Section 1)
- Article type: Research article (ArchSig Advent Calendar 2026 — Day 3: SHIGURE Engine Part 1 — Mathematics)
- Target audience: Software engineers, software architects, and developers interested in formal methods or computer algebra. No prior background in algebraic geometry (schemes, stacks, ideals, etc.) is assumed.
- Takeaways:
  1. Diverse software engineering questions (repairs and contradiction proofs, integer constraints, resilience to the next small change, multi-PR gluing, infinite operation sequences, and partial observation) can all be computed on one unified geometric space built directly from design Laws.
  2. Schemes and stacks are not metaphors: keeping the same geometric space while changing what number system is plugged in, how local spaces are glued, or how ideals are pulled back turns each question into an exact calculation.
  3. How the formal foundations of SHIGURE (signature, structure, Law as a sequent, structure-preserving morphisms, and representability) unify all five problems and map directly onto the pure-Rust algorithms covered on Day 4.
-->

# SHIGURE Engine (Part 1): The Mathematics — One Geometry for Software Engineering Problems

*How a single geometric space built from design Laws unifies repairs, integer obstructions, change resilience, multi-PR merging, and bounded observation.*

> **ArchSig Advent Calendar 2026 — Day 3**
> Across 14 days (Dec 12–25), this series explores **ArchSig v0.6.0**, its calculation engine, and practical workflows. Each article is written to stand on its own.
> For an overview and documentation, see the [ArchSig website (iroha1203.dev/archsig)](https://iroha1203.dev/archsig/).

As AI coding agents write code faster than humans can read it, the hardest part of software engineering is shifting from "how to implement this" to **"whether we can change and merge code without breaking the specifications and design rules we care about."**

To turn that judgment from guesswork into deterministic **calculation**—where the same inputs always yield the same answer—I built **ArchSig** (v0.6.0), a language-agnostic CLI written in Rust. At its core sits the **SHIGURE Engine**, built on concepts from modern algebraic geometry: **schemes** and **stacks**.

Over today (Day 3) and tomorrow (Day 4), we will dissect the SHIGURE Engine as a two-part set: **the mathematics (Day 3)** and **the pure Rust architecture (Day 4)**.

Today's question is simple: **how can one single geometric structure solve so many different software engineering problems at once?** You do not need any prior background in algebraic geometry. Starting from small, hand-computable examples in an RPG, we will build one geometric space first, and then use **that exact same space** to solve five distinct engineering problems one by one.

---

## 1. Why a Pass/Fail Checker Is Not Enough

Most verification tools look at your current code and return a binary verdict: pass (○) or fail (×). That is useful, but the questions engineering teams actually struggle with lie one step further:

1. **Repairs and contradiction proofs**: When a rule is violated, what are all the valid ways to fix it while keeping designated parts fixed—and if no fix exists, why is it structurally impossible?
2. **Integer constraints**: How do we catch cases that look solvable with fractions or floats, yet are impossible for whole-number counts or slots?
3. **Change resilience**: Between two designs that both pass every current test, which one will break under the next small requirement change?
4. **Multi-PR merging**: When multiple teams or PRs evolve overlapping parts of a system in parallel, can their changes be glued together without breaking global consistency?
5. **Infinite operation sequences and partial observation**: Can we prove that *any* sequence of operations stays safe—and before reading an entire large codebase, what is the minimal extra fact we need to inspect to settle the verdict?

Rather than tackling these five problems with disconnected tools and heuristics, **SHIGURE**—the latest formulation of Algebraic Architecture Theory (AAT)—computes all of them on **one single geometric space** generated directly from your design rules (**Laws**).

---

## 2. Building "One Geometry" (Space ${M}$) First

Before looking at any abstract definitions, let us build the central geometric object of SHIGURE on a tiny, hand-computable example.

### From Testing (Sampling Points) to Schemes (Grasping the Space)

Consider an RPG quest reward split. A total quest budget ${B}$ is divided among vanguard share ${x}$, rearguard share ${y}$, and bonus pool ${z}$, governed by two design rules (**Laws**):

1. Shares sum to the total budget: $x + y + z = B$
2. The vanguard receives twice the rearguard's share: $x = 2y$

First, move everything to one side to write the mismatch (**residual**) of each rule as a polynomial:

$$
f_1 = x + y + z - B, \qquad f_2 = x - 2y
$$

Satisfying the rules means $f_1 = 0$ and $f_2 = 0$. The set of all algebraic consequences implied by these polynomials is called an **ideal**, written $I = (f_1, f_2)$. Quotienting the polynomial ring ${A}$ by ${I}$ to form $A / I$ simply means doing algebra in a world where $f_1 = 0$ and $f_2 = 0$—treating every mismatch implied by the rules as zero.

Viewing this rule-baked algebraic world $A / I$ directly as a single geometric space gives us an **affine scheme**: $M = \mathrm{Spec}(A / I)$.

Conventional tests sample a handful of points from an infinite input space. By contrast, the scheme $M = \mathrm{Spec}(A / I)$ captures **the entire space of valid implementations and repairs** using finitely many polynomials.

### One Space ${M}$, Five Engineering Problems

This is the key idea of the entire article. SHIGURE does not bolt together five unrelated branches of mathematics. **Once you build the single space ${M}$ from your Laws, all five problems from Section 1 are solved by changing what you plug into—or do with—that exact same space ${M}$.**

| Engineering Question | Operation on the Same Space ${M}$ | What You Get |
| --- | --- | --- |
| 1. All valid repairs / why it is impossible | Inspect the shape of ${M}$ and whether it is empty ($1 = 0$) | Full family of repairs (degrees of freedom) or a checkable contradiction proof |
| 2. Solvable over integers, not just fractions? | Switch the number system plugged into ${M}$ from $\mathbb{Q}$ to $\mathbb{Z}$ | Exact integer solution family, or a verifiable integer obstruction |
| 3. Will it survive the next small change? | Plug infinitesimal numbers $\varepsilon$ ($\varepsilon^2 = 0$) into ${M}$ | Whether the change admits a first-order lift |
| 4. Merging multiple teams / PRs | Glue local spaces without collapsing symmetries (stacks) | Global merge obstructions even when every pair passes |
| 5. Infinite operation sequences & partial reads | Pull ${M}$ back through operations / test ${M}$ with missing slots | Finite-step safety proofs and minimal next observations |

Let us walk through all five problems on this single space ${M}$.

---

## 3. Solving Five Software Engineering Problems on the Same Geometry

### 3.1 [Inspecting the Shape & Emptiness of ${M}$] Repair Spaces and Proofs of Contradiction

First, we inspect $M = \mathrm{Spec}(A/I)$ directly. Fix the quest budget to $B = 100$ in our reward split ($f_1 = x + y + z - B,\ f_2 = x - 2y$).

- **From checking a point to computing a family of repairs**: Leaving ${y}$ free immediately yields the entire 1-parameter repair family $x = 2y$, $z = 100 - 3y$.
- **Adding constraints enlarges the ideal**: Adding "fix the bonus pool to $z = 10$" simply adds $z - 10$ to ${I}$, narrowing the space to the unique point $(x, y, z) = (60, 30, 10)$.

Even more valuable is what happens when **no fix exists (the space is empty)**.

Suppose another team adds two more constraints on top of $f_1 = x + y + z - 100$:

- $g_1 = x + y - 90 = 0$ (vanguard + rearguard must equal 90)
- $g_2 = z - 20 = 0$ (bonus pool must equal 20)

Intuitively, $90 + 20 = 110 \neq 100$. In the language of ideals, this contradiction appears as an explicit polynomial combination producing the constant ${1}$:

$$
\frac{1}{10}\,f_1 - \frac{1}{10}\,g_1 - \frac{1}{10}\,g_2
= \frac{1}{10}\bigl((x+y+z-100) - (x+y-90) - (z-20)\bigr)
= 1
$$

If every rule holds ($f_1 = g_1 = g_2 = 0$), the left-hand side must be ${0}$, forcing $0 = 1$.

The weight vector $(1/10,\,-1/10,\,-1/10)$—the **cofactors**—is a machine-checkable certificate showing *exactly which design rules collided and how*. Instead of returning an opaque "no solution found," ideal computation returns an independently verifiable proof of impossibility.

---

### 3.2 [Switching the Number System from $\mathbb{Q}$ to $\mathbb{Z}$] Solvable Over Rationals, Impossible Over Integers

Next, we use the exact same geometric mechanism—building a space ${M}$ from design rules—and change only one thing: **the number system (coefficient ring) we plug into it**.

Software engineering constantly hits a wall that continuous approximations gloss over: **whether a value may be a fraction ($\mathbb{Q}$) or must be an integer ($\mathbb{Z}$)**.

In the same RPG, consider equipment skill slots. Suppose a player equips ${a}$ heavy skills and ${b}$ support skills, each consuming 2 slots:

- **Total budget = 6** ($2a + 2b = 6$): Dividing by 2 gives $a + b = 3$, yielding an infinite family of integer solutions $(a, b) = (3 - k, k)$ for any integer ${k}$.
- **Total budget = 5** ($2a + 2b = 5$): Plugging in the **rationals ($\mathbb{Q}$)** produces plenty of solutions—for instance, $(a, b) = (1, 3/2)$.

But players cannot equip "1.5 support skills." Yet continuous optimizers and intuitive LLM suggestions routinely slip past integer walls by proposing "close enough" values or rounding.

Over the **integers ($\mathbb{Z}$)**, $2a + 2b$ is always even and can never equal the odd number ${5}$. Reducing modulo ${2}$ immediately yields $0 \equiv 1 \pmod 2$, proving an **integer obstruction**. The exact same equations behave completely differently over $\mathbb{Z}$ than over $\mathbb{Q}$.

In real systems with dozens of coupled constraints, parity mismatches are invisible to the naked eye. The SHIGURE Engine converts integer linear systems into **Smith Normal Form (SNF)**—a standard diagonalization using only invertible integer transformations—which decouples the system into independent divisibility checks $d_i \mid b'_i$. When solutions exist, SNF returns a particular solution plus all integer degrees of freedom with zero floating-point rounding. When a system is solvable over $\mathbb{Q}$ but blocked over $\mathbb{Z}$, the engine runs local prime-power tests over $\mathbb{Z}/p^\alpha\mathbb{Z}$ to return a verifiable obstruction witness pinpointing the exact prime modulus that failed.

---

### 3.3 [Plugging Infinitesimal Changes $\varepsilon$ into ${M}$] Passes Today, Breaks Tomorrow

Now we plug a third, more surprising number system into the space ${M}$ built from our design rules. This reveals the decisive reason SHIGURE uses **schemes** rather than ordinary solution sets (classical algebraic varieties).

#### Two Designs That No Current Test Can Tell Apart

Compare two candidate designs that adjust an internal tuning parameter ${x}$ in response to a difficulty offset ${t}$:

- **Design A**: $x - t = 0$
- **Design B**: $x^2 - t = 0$

In the current release, the difficulty offset is $t = 0$. Plugging in $t = 0$ gives:

- Design A: $x = 0$
- Design B: $x^2 = 0$

If you only look at the *set of solutions* over ordinary numbers, both Design A and Design B collapse to the exact same single point **$x = 0$**. You could write a hundred tests against today's spec and never observe a single behavioral difference between them.

#### Probing ${M}$ with an Infinitesimal Requirement Change $\varepsilon$

Now imagine a small requirement tweak arriving in the next sprint. Just as we switched from $\mathbb{Q}$ to $\mathbb{Z}$, we plug the **ring of dual numbers** $k[\varepsilon]/(\varepsilon^2)$—where $\varepsilon^2 = 0$ discards second-order terms so we can inspect pure first-order change—into the same space ${M}$, and nudge the requirement to $t = \varepsilon$:

- **Design A** ($x - \varepsilon = 0$): Setting $x = \varepsilon$ satisfies the equation cleanly at first order.
- **Design B** ($x^2 - \varepsilon = 0$): For *any* first-order adjustment $x = c\varepsilon$, we get $(c\varepsilon)^2 - \varepsilon = c^2\varepsilon^2 - \varepsilon = -\varepsilon \neq 0$. No first-order lift exists.

Both curves are smooth at the origin. What differs is **the projection onto the ${t}$-axis**. In Design B, $t = x^2$, so a first-order change in ${x}$ at zero produces no first-order change in ${t}$. The projection fails to be smooth there, and we just saw the resulting **first-order lifting obstruction**.

![Identical at t = 0, but Design A follows t = ε while Design B hits a first-order obstruction](../assets/archsig_advent_day03_smooth_vs_singular_en.png)

Because a scheme retains the quotient ring $A/I$ rather than throwing away the algebra to keep only point sets, it preserves **nilpotent directions** (the difference between $x = 0$ and $x^2 = 0$).

That familiar engineering intuition—"it passes all tests today, yet the moment requirements move an inch the whole architecture fractures"—becomes a computable property on ${M}$: whether a requirement change lifts, checked via first-order linearization (the Jacobian matrix, the multivariable derivative). The same deformation machinery extends naturally to **multi-change interference**, where two PRs that each lift cleanly on their own collide via second- or third-order mixed obstructions when combined.

---

### 3.4 [Gluing Local Spaces Together] Multi-Team and Multi-PR Merging (Stacks)

So far we have examined a single module's space ${M}$. In real projects, multiple teams and PRs evolve overlapping local spaces $M_1, M_2, M_3$ in parallel and merge at shared interfaces.

#### Collapsing Isomorphic Designs Destroys Orientation

Suppose a module has two interchangeable buff slots (Slot 1 and Slot 2). Swapping them gives a reversible mapping that preserves every rule and external behavior (**an isomorphism**). Such a reversible, structure-preserving self-mapping is called an **automorphism (symmetry)**.

If you naively collapse all isomorphic designs into a single point (forming a plain quotient set), disaster strikes at merge time. When the Combat team and the Event team glue their local spaces across a shared interface, **the information about *which* slot mapped to *which* (the isomorphism itself) has been thrown away**.

The mathematical structure built specifically to preserve this is a **quotient stack** $[X / G]$:

- A plain quotient set crushes isomorphic objects into one point and discards symmetries.
- A **quotient stack** $[X / G]$ keeps objects *together with* the symmetries (isomorphisms) between them as a groupoid.

#### Pairwise Green, Globally Broken

The power of stacks and local-to-global gluing shines brightest when **three or more modules** interact. Imagine three teams—**Combat**, **Event**, and **UI**—each modifying a shared status contract:

- Combat ↔ Event boundary check: **OK**
- Event ↔ UI boundary check: **OK**
- UI ↔ Combat boundary check: **OK**

Yet when you compose all three boundary transitions around the loop, **Slot 1 and Slot 2 come back flipped**. Like Escher's Penrose stairs, every pairwise connection looks valid in isolation, yet no single global model can glue all three together.

![Three-Team Gluing Obstruction (Cocycle / Holonomy): every pairwise boundary passes, yet composing around the loop flips Slot 1 and Slot 2](../assets/archsig_advent_day03_cocycle_triangle_en.png)

SHIGURE builds a **Čech cochain complex** from pairwise and triple patch overlaps, computing local-to-global mismatches as **cohomology** and around-the-loop symmetry twists as **holonomy**. The classic engineering nightmare—"every PR was green in isolation, and main broke on merge"—is captured directly as a gluing obstruction of local spaces.

---

### 3.5 [Pulling ${M}$ Back Through Operations & Testing Incomplete Spaces] Infinite Sequences and Partial Observation

Finally, the same space ${M}$ overcomes two classic scaling barriers in large codebases: **infinitely many operation sequences** and **codebases too large to read in full**.

#### Pulling ${M}$ Back Through Operations: Proving All Sequences Safe in Finite Steps (Maximal Safe Scheme)

In stateful systems—such as acquiring, spending, and upgrading items—we often want to know whether *any* sequence of operations of *any* length can ever violate an invariant. Because there are infinitely many sequences, naive enumeration never terminates.

Here, the **Noetherian property** of polynomial rings (Hilbert's Basis Theorem: every ascending chain of ideals stabilizes in finitely many steps) does the heavy lifting. Starting from the invariant ideal $I_0$, the engine pulls the equations back one step through every allowed operation to form $I_1$, then $I_2$, and so on:

$$
I_0 \subseteq I_1 \subseteq I_2 \subseteq \dots \subseteq I_{m_0} = I_{m_0 + 1}
$$

![Pullback Ascending Chain and Maximal Safe Scheme: Noetherian stabilization proves safety for all operation sequences at finite word length m₀](../assets/archsig_advent_day03_safe_scheme_chain_en.png)

Try it by hand on an invariant $I_0 = (x - y)$ requiring displayed attack ${x}$ to equal actual attack ${y}$:

- **Safe operation**: $T(x, y) = (2x,\, x + y)$. Pulling $x - y$ back gives $2x - (x + y) = x - y \in I_0$. The chain stabilizes at **$m_0 = 0$**—proving that if $x = y$ initially, repeating ${T}$ a million times can never break the invariant.
- **Broken operation**: $T(x, y) = (x + 1,\, y + 2)$. Pulling back adds $(x + 1) - (y + 2) = x - y - 1$. Subtracting gives $(x - y) - (x - y - 1) = 1$, collapsing the ideal to the whole ring and proving immediately that *no* initial state survives even one step.

For unguarded polynomial operations (and piecewise polynomial operations with finite control states), stabilization is guaranteed at a finite word length $m_0$, yielding the **maximal safe scheme** of all safe initial states. When operations contain general numeric guards (like `if hp > 10`), uniform finiteness does not hold in general; the engine refuses to approximate, returns `undetermined`, and hands off automatically to **TLA+ (TLC)** for bounded model checking.

#### Deciding When the Space Still Has Holes (Partial Observation Without Guessing)

Reading every line of a large codebase before checking a single rule is unrealistic. When slots remain unobserved (`missing`), the space ${M}$ is only partially specified—and ArchSig strictly refuses to conflate "unobserved" with `0` or `false`.

Partial evaluation uses **strong Kleene three-valued logic** (true, false, unknown). On top of that, the engine evaluates a four-level quantifier hierarchy across all possible completions of the missing slots—checking whether *some* completion has a fix, whether *every* completion has a fix, or whether *one single fix* works across all completions. This cleanly separates cases already refuted by known facts (`refuted`) from genuinely open cases (`undetermined`), and in the latter case computes the **minimal set of additional slots to inspect** (minimal hitting sets) to settle the answer.

---

## 4. The Reveal: Why One Geometry Unifies All Five Problems

Why did all five problems above fit cleanly onto the exact same space ${M}$? Here are the four formal building blocks of SHIGURE that tie everything together underneath.

### (1) Signature $\Sigma$ and Structure ${A}$ (Vocabulary and Implementation)

We first declare what kinds of entities, operations, relations, and quantities exist as a **signature** $\Sigma$, consisting of a set of types (sorts) and four families of declarations:

1. **Total operations** $f : (s_1, \dots, s_n) \to t$ (defined on all inputs)
2. **Partial operations** $p : (s_1, \dots, s_n) \rightharpoonup t$ (defined only on inputs satisfying a guard or precondition)
3. **Relations** ${r}$ with argument sorts $(s_1, \dots, s_n)$ (structural constraints or dependencies)
4. **Quantities** $q : (s_1, \dots, s_n) \to v$ (observed values such as reward points or costs, landing in a value sort ${v}$)

Assigning a concrete set (carrier) $X_s(A)$ to each sort ${s}$ together with concrete maps, partial-operation domains $D_p^A$, and relation subsets yields a **structure** ${A}$. For example, ${r}$ is interpreted as a subset $r^A \subseteq X_{s_1}(A) \times \cdots \times X_{s_n}(A)$. In engineering terms, the signature is the schema (`*.atoms`), and a structure is a concrete implementation or architectural snapshot.

### (2) Law and Model (Formalizing What Must Stay True)

Formulas built from equalities, relations, operation graphs, truth constants ($\top, \bot$), conjunction ($\wedge$), disjunction ($\vee$), and existential quantification ($\exists$) are called **positive formulas**. A **Law** $\ell$ is defined over a finite typed variable context $\Gamma_\ell$ as a pair of positive formulas—a precondition $\iota_\ell$ and a conclusion $\chi_\ell$—written as a **sequent**:

$$
\iota_\ell \ \vdash_{\Gamma_\ell}\ \chi_\ell
$$

Letting $I_\ell^A = \{ \gamma \in X_{\Gamma_\ell}(A) \mid A \models \iota_\ell(\gamma) \}$ be the set of inputs satisfying the precondition, structure ${A}$ satisfies Law $\ell$ ($A \models \ell$) if and only if:

$$
A \models \ell \quad\Longleftrightarrow\quad \forall \gamma \in I_\ell^A,\ A \models \chi_\ell(\gamma)
$$

Unconditional equational laws (like $x + y + z = B$ or a state-update law $g(p(a, v)) = v$) simply set $\iota_\ell = \top$. A **theory** $\mathbb{T}$ is a signature $\Sigma$ paired with its required Laws, and a **model** is any structure ${A}$ satisfying all of them.

### (3) Structure-Preserving Morphisms $h : A \to B$ (Changes and Symmetries)

Refactoring or relating modules is modeled as a **structure-preserving morphism** $h : A \to B$: a family of maps $h_s : X_s(A) \to X_s(B)$ preserving all operations, quantities, relations, and partial-operation domains:

$$
h_t\bigl(f_A(\boldsymbol{a})\bigr) = f_B\bigl(h_{\boldsymbol{s}}(\boldsymbol{a})\bigr), \qquad
\boldsymbol{a} \in D_p^A \implies h_{\boldsymbol{s}}(\boldsymbol{a}) \in D_p^B \ \text{and}\ h_t\bigl(p_A(\boldsymbol{a})\bigr) = p_B\bigl(h_{\boldsymbol{s}}(\boldsymbol{a})\bigr)
$$

When a model carries a public observation (such as a public API $o_A : X_s(A) \to O$), requiring $o_B \circ h_s = o_A$ captures changes that preserve external behavior. The "reversible, structure-preserving self-mappings" (automorphisms) from Section 3.4 are formally invertible structure-preserving morphisms $A \xrightarrow{\sim} A$. Models and structure-preserving morphisms form the **semantic category** $\mathcal{A}_{\mathbb{T}}$.

### (4) Representability — The One Equation Holding Everything Together

For an equational Law $\ell = (\iota_\ell \vdash_{\Gamma_\ell} t = t')$ whose value sort carries a commutative ring, we form its **residual** $\rho_{\ell, A}(\gamma) = \mathrm{ev}_A(t, \gamma) - \mathrm{ev}_A(t', \gamma)$.

Fix the state structure ${S}$ and consider polynomial equations whose inputs are determined by ${S}$ alone. Build the polynomial ring $A_S$ with one variable $t_{j,x}$ for each value $q_j(x)$ of a quantity at an input. The ideal $I_S = (\rho_\ell(\gamma))$ generated by all required residuals gives the affine scheme $M_S = \mathrm{Spec}(A_S / I_S)$. Then, for *every* commutative coefficient ring (${k}$-algebra) ${R}$, the set $\mathrm{QMod}_S(R)$ of all quantity models over ${R}$ satisfying the required Laws is in natural bijection with morphisms into $M_S$ (**representability**):

$$
\mathrm{QMod}_S(R) \ \cong\ \mathrm{Hom}_{k\text{-}\mathrm{Alg}}(A_S / I_S,\, R) \ \cong\ \mathrm{Hom}_k(\mathrm{Spec}\,R,\, M_S)
$$

Everything we did in Section 3 flows straight out of this single equation:

- Plug in $R = \mathbb{Q}$ to get the **repair space** and **contradiction cofactors** (Section 3.1).
- Switch to $R = \mathbb{Z}$ or $\mathbb{Z}/p^\alpha\mathbb{Z}$ on the exact same $M_S$ to get **integer solutions and integer obstructions** (Section 3.2).
- Plug in $R = k[\varepsilon]/(\varepsilon^2)$ on the exact same $M_S$ to distinguish **which designs can adapt at first order** to the next small change (Section 3.3).
- Bundle local spaces $M_S$ together with their structure-preserving symmetries to get **multi-PR gluing via stacks** (Section 3.4).
- Pull the same ideal $I_S$ back through operations to get the **maximal safe scheme**, or leave unobserved slots open to get **minimal observation plans** (Section 3.5).

The moment you declare your Laws, one single geometric object $M_S$ emerges as the universal vessel for every number system ${R}$ and every structural check. That is why one geometry can compute so many different software engineering problems.

---

## Summary: From One Geometry to Tomorrow's Pure Rust Engine (Day 4)

None of these structures are "algebraic-geometry-inspired metaphors." Every one of them maps one-to-one onto a concrete algorithm running in pure Rust with zero external solvers:

| Engineering Question | Operation on the One Geometry ($M_S$ / Stack) | Core Engine Algorithms |
| --- | --- | --- |
| What are all valid repairs / why is it impossible? | Inspect residual ideals & affine scheme $\mathrm{Spec}(A_S / I_S)$ | Cofactor-tracking Gröbner bases, rational halfspace elimination |
| Is it solvable over integers, not just rationals? | Switch coefficient ring plugged into $M_S$ ($\mathbb{Q} \to \mathbb{Z}$) | Smith Normal Form (SNF), prime-power $\mathbb{Z}/p^\alpha\mathbb{Z}$ local tests |
| Will it survive the next small requirement change? | Plug dual numbers $k[\varepsilon]/(\varepsilon^2)$ into $M_S$ | Jacobian first-order lift checks, syzygies, higher-order deformation tests |
| Can multiple teams/PRs merge cleanly? | Glue local spaces preserving symmetries (quotient stack $[X/G]$) | Čech cochain complexes, cohomology, holonomy, tree-decomposition merge |
| Can we check all operation sequences / decide without reading everything? | Pull $I_S$ back through operations / evaluate with unobserved slots | Pullback ideal chains, strong Kleene partial evaluation, minimal hitting sets |

The correctness of these general theorems is not re-proved per project; the underlying theory is formalized and verified in **Lean 4**, separating the proof layer (Lean 4) from the reusable execution layer (the Rust SHIGURE Engine).

So how do you actually implement this entire algebraic-geometry calculation kernel as a **single pure-Rust binary with zero external solvers**, while ensuring it never blows up, never lies, and always checks its own answers?

Tomorrow on **Day 4 — "SHIGURE Engine (Part 2): The Pure Rust Architecture"**, we will open the hood and walk through the architecture and engineering trade-offs.

---

- **Repository**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2
- **ArchSig v0.6.0 Release**: https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/releases/tag/v0.6.0
