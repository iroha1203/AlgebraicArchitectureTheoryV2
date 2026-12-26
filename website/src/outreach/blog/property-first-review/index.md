---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Code Review Starts with What Must Stay True",
  "title": "Code Review Starts with What Must Stay True | iroha1203.dev",
  "description": "AI writes code faster than humans can review it. How starting from Laws—what must remain true—guides targeted code observation and mathematical verification.",
  "dateStr": "2026-10-25",
  "tags": [
    "ArchSig",
    "Code Review",
    "AI Coding"
  ],
  "cover": "/assets/outreach/code_review_what_must_stay_true_cover_v2.jpg",
  "ogImage": "/assets/outreach/code_review_what_must_stay_true_cover_v2.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 134,
  "hashnodeUrl": "https://blog.iroha1203.dev/code-review-starts-with-what-must-stay-true"
}
---

## Summary

- When AI produces code faster than humans can read it, code review can start from the properties that must remain true (**Laws**) and extract only the facts (**Atoms**) needed to verify them.
- A real bug from [django-oscar](https://github.com/django-oscar/django-oscar) (PR #4594 and PR #4598) shows how **ArchMap** and **ArchSig v0.6.0** catch unintended side effects from explicit Laws.
- Treating Laws as equations in **Algebraic Architecture Theory (AAT)** connects coarse-grained observation (the Atlas theorem), gluing (the SAGA comparison theorem), scoped repair (Ariadne), and local reconstruction in one framework.

## 1. From reading every line to observing code

Software development has long assumed that people read and understand the code. Clear naming and modular decomposition exist so a human reader can follow intent.

When AI generates code continuously, human reading speed becomes the bottleneck. Reviewing a change requires checking not only the diff, but surrounding logic and existing requirements as well.

An alternative is to treat code as something to *observe*: state which properties a change must preserve, extract the information needed to check those properties, and judge the change by what it preserves and what it alters rather than by rereading the entire implementation.

## 2. Express required properties as Laws

A **Law** states a property software must satisfy—how it behaves, how it is structured, or what must remain true across a change. Functional specifications, design rules, API compatibility policies, and business rules all state requirements on software; Laws place them in a single framework.

Once the subject and condition are explicit, ordinary engineering requirements become Laws:

| Requirement source | Property to preserve | What to examine |
| --- | --- | --- |
| Functional specification | Create order lines in basket order | Code that creates order lines |
| Design rule | The UI layer must not call the persistence layer directly | Calls and layer membership |
| API compatibility policy | Preserve existing response fields after a change | Response definitions before and after the change |
| Business rule | A refund must not exceed the amount paid | Relationship between payment and refund amounts |

## 3. Define an Atom vocabulary for checking Laws

Checking a Law requires deciding what to inspect in the code and how to record it. **Atom definitions** supply that vocabulary, and each extracted fact is recorded as an **Atom**.

Checking “the UI layer must not call the persistence layer directly” requires recording call edges and layer membership; checking order-line sequencing requires recording operation kinds and processing order. Different Laws call for different observations of the same codebase. An **ArchMap** collects the extracted Atoms together with their source references.

| Element | Role |
| --- | --- |
| Law | States a property the subject must satisfy |
| Atom definitions | Define the kinds of subjects and values to record |
| ArchMap | Records observed facts in that vocabulary, with source references |

AI observes the code to populate an ArchMap, and the observed values are checked against the Laws.

Because Laws and Atoms are defined in semantic terms—such as “create an order line” or “allocate stock”—the same Laws apply across languages and frameworks like Python and Java. AI can trace logic spanning multiple functions and record its business role, capturing semantic facts beyond syntax and types.

## 4. A real example: fixing stock allocation changed display order

[django-oscar](https://github.com/django-oscar/django-oscar), a Python/Django e-commerce framework, provides a concrete case where a stock-allocation fix altered the display order of purchased items.

When placing an order, the code created order lines from the basket and allocated stock in a single loop:

```python
for line in basket_lines:
    create_order_line(line)
    allocate_stock(line)
```

To acquire stock locks in a consistent order across concurrent orders, a change sorted basket lines by their stock records before iterating:

```python
for line in sort_by_stockrecord(basket_lines):
    create_order_line(line)
    allocate_stock(line)
```

Stock allocation became consistently ordered, but order-line creation was reordered along with it. If a basket held a notebook then a pen whose stock records sorted in reverse, the pen's order line was created first. Because django-oscar retrieved order lines in primary-key order, item ordering changed on order detail pages, invoices, and emails.

### State the two Laws

| Law | Property |
| --- | --- |
| L1 | Allocate stock in stock-record order |
| L2 | Create order lines in basket order |

L1 is the intended fix; L2 is the existing behavior that must remain intact.

### Extract operations and order into an ArchMap

Define three Atom fields:

| Field | What to record |
| --- | --- |
| `kind` | Order-line creation or stock allocation |
| `sequence` | Basket order or stock-record order |
| `loop` | Which loop contains the operation |

Recording `loop` exposes why both operations changed together. Having AI read the code before and after sorting yields:

| Version | Operation | Order | Loop |
| --- | --- | --- | --- |
| Before the change | Create order line | Basket order | 1 |
| Before the change | Allocate stock | Basket order | 1 |
| After sorting | Create order line | Stock-record order | 1 |
| After sorting | Allocate stock | Stock-record order | 1 |

Each entry links back to its source location for direct inspection.

### Check with ArchSig and split the loop

Passing the Atom definitions, Laws, and ArchMaps to **ArchSig v0.6.0** gives:

| Version | L1: allocate in stock-record order | L2: create order lines in basket order |
| --- | --- | --- |
| Before the change | Not satisfied | Satisfied |
| After sorting | Satisfied | Not satisfied |

Writing both requirements as Laws catches the regression in L2 immediately alongside the fix in L1.

Because the ArchMap shows both operations sharing loop 1, splitting the loop resolves the conflict:

```python
for line in basket_lines:
    create_order_line(line)

for line in sort_by_stockrecord(basket_lines):
    allocate_stock(line)
```

This matches the actual django-oscar history: PR #4594 introduced the stock-ordering change, and PR #4598 separated the loops. Re-observing the repaired code gives:

| Operation | Order | Loop |
| --- | --- | --- |
| Create order line | Basket order | 1 |
| Allocate stock | Stock-record order | 2 |

ArchSig confirms that both L1 and L2 hold. Treating both formal specifications and team conventions as Laws puts intended fixes and preserved invariants on the same checklist.

## 5. Treating Laws as equations and exploring the solution space

Expressing Laws as equations lets us search for repairs among their solutions. Let $x$ be a tuple of variables and write the Laws as

$$
f_1(x) = 0, \quad f_2(x) = 0, \quad \ldots, \quad f_m(x) = 0.
$$

Their common solution set is

$$
\mathcal{S} = \{ x \mid f_1(x) = \cdots = f_m(x) = 0 \}.
$$

Diagnosis checks whether the current state belongs to $\mathcal{S}$; repair searches within $\mathcal{S}$ for a target state. The same Laws drive both.

### Narrowing choices geometrically

For rational variables $u, v$, the single equation $u + v = 2$ has infinitely many solutions $(t, 2 - t)$, including $(0, 2)$, $(1, 1)$, and $(2, 0)$. Adding $u - v = 0$ gives

$$
\begin{cases}
u + v = 2, \\
u - v = 0,
\end{cases}
$$

whose unique solution is $(u, v) = (1, 1)$ (since $2u = 2$). Adding $u = 0$ leaves no solution.

Geometrically, $u + v = 2$ and $u - v = 0$ are lines intersecting at $(1, 1)$. Algebraic geometry formalizes this correspondence through polynomials and rings. **Algebraic Architecture Theory (AAT)** applies this viewpoint to software structures, constructing Law equations and solution spaces from state and operation data; ArchSig implements this analysis.

### Change permissions restrict the search space

Repair rarely allows changing every variable. If $x_0$ is the current state and $\mathcal{A}(x_0)$ is the set of states reachable by permitted changes, valid repairs lie in

$$
\mathcal{A}(x_0) \cap \mathcal{S}.
$$

Starting from $(0, 2)$ in the system above, fixing $u = 0$ and varying only $v$ cannot reach $(1, 1)$; permitting both to vary reaches it. Repairability depends on the permitted change scope even when the Laws stay fixed.

## 6. One structure built from Atoms and Laws

AAT combines Atoms, Laws, operations, and part-to-part relationships into a single mathematical object so that diagnosis, repair, migration comparison, and reconstruction all operate on the same foundation—developed in *[Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction](https://arxiv.org/abs/2609.27638)*.

The paper calls this combined structure—Atoms, Laws, allowed operations, decomposition into parts with overlaps, and discrepancy measurement—a *full geometry*. Familiar engineering questions map directly onto it:

| Software question | Mathematical question |
| --- | --- |
| Can individually correct parts conflict when combined? | Can local states be glued into a global state? |
| Can we omit detail and still detect the same problems? | Is diagnosis preserved when the reading changes? |
| Do different orders of changes or migration paths remain consistent? | Do structures and operations obtained along different paths correspond? |
| What changes preserve the requirements? | Can we classify structure-preserving maps? |
| Can descriptions from separate teams determine the overall design and its changes? | Can we reconstruct objects and maps from local data? |

For example, preserving an operation across a data-format conversion $h : X \to Y$ with operations $T_X, T_Y$ is the commutation condition

$$
h(T_X(x)) = T_Y(h(x)),
$$

meaning that operating then converting matches converting then operating.

## 7. When omitting detail preserves diagnosis

A *reading* $q$ extracts information from an object $x$; grouping cases without keeping every distinction is *coarse-graining*. A Law evaluation $L$ can be decided from the observation $q(x)$ alone when there exists $\bar{L}$ such that

$$
L(x) = \bar{L}(q(x)).
$$

For $x = (u, v)$ and $q(u, v) = u + v$, the observation decides $u + v = 2$ but not $u = v$, since $(0, 2)$ and $(1, 1)$ both give $2$. Likewise, checking layer-call rules requires only call edges and layer membership, whereas checking refund bounds requires payment and refund amounts. Choosing the Law first determines what detail can safely be omitted.

### The Atlas theorem

Between parts A, B, and C, suppose pairwise discrepancies around the cycle A → B → C → A sum to $1$. Adjusting each part by $u_A, u_B, u_C$ shifts edge discrepancies by $u_B - u_A$, $u_C - u_B$, and $u_A - u_C$, whose sum is always zero:

$$
(u_B - u_A) + (u_C - u_B) + (u_A - u_C) = 0.
$$

The cycle sum of $1$ survives every local adjustment as an *obstruction class*.

The **Atlas theorem** gives conditions under which obstruction classes correspond one-to-one between a fine reading and a coarse reading: both readings must evaluate the Laws, and overlaps and discrepancy calculations must correspond. When a module-level summary satisfies the Atlas conditions, it finds the exact same inconsistencies as a function-level inspection—giving a mathematical criterion for how much code needs to be read.

## 8. Gluing, scoped repair, and local reconstruction

Solving parts of a system separately does not guarantee a global solution unless shared variables agree. Solving $u + v = 2$ with $(0, 2)$ and $v + w = 3$ with $(1, 2)$ conflicts on $v$; choosing $(2, 1)$ for the second yields the glued global solution $(u, v, w) = (0, 2, 1)$. AAT studies gluing and its obstructions via sheaves and cohomology:

- **SAGA comparison theorem**: Connects obstructions built from repair operations with obstructions built from Law equations, so compatibility of multi-service repairs can be decided algebraically when the correspondence conditions hold.
- **Ariadne (relative boundary repair)**: Fixes a permitted change scope and computes repairs or impossibility certificates. Sharing a single correction $u$ for $u = x$ and $u = y$ is solvable only when $x = y$, with $y - x \neq 0$ certifying impossibility; permitting a second correction $v$ gives $u = x, u + v = y$, solvable for all $x, y$ via $u = x, v = y - x$.
- **Observation for concrete repair**: In $u = x, u + v = y$, feasibility holds for all $x, y$ ($0$ observations needed), whereas returning concrete values $(u, v)$ requires knowing $x$ and $y - x$. Repair equations therefore identify which missing values AI should inspect next.
- **Local reconstruction theorem**: The main theorem of the Rising Sea paper, giving conditions under which local descriptions from separate engineers or AI agents—covering components, operations, Laws, and agreement on overlaps—assemble into a global structure and a global structure-preserving change.

## 9. Connections to formal methods and computability limits

Formal methods such as [TLA+](https://proofs.tlapl.us/) and [Alloy](https://alloytools.org/about) also specify desired properties explicitly and check them via model checking or counterexample search, though keeping a separate specification model synchronized with evolving code requires ongoing maintenance. Languages like [Bend 2](https://github.com/bendlang/bend) embed `law` declarations and compiler-checked proofs directly alongside code.

Applying AAT through ArchSig keeps the source code as the single source of truth: Laws state what must hold, while an ArchMap is regenerated from the code on demand rather than maintained by hand in parallel. AI can keep writing code at full speed while observation and diagnosis run at chosen checkpoints.

At the same time, [Rice's theorem](https://cs.stanford.edu/people/trevisan/cs154-12/noterice.pdf) guarantees that no algorithm can decide a nontrivial semantic property of every program while always terminating. That is why explicitly scoping which Laws are checked within finite models or linear equations is essential: within that scope, diagnosis and repair remain computable.

## 10. Closing

The next step for ArchSig is closing the loop from scoped diagnosis to repair: specify what may change, compute candidate repairs in the model, surface obstructions when none exist, prompt AI for missing observations when needed, and verify the applied change through re-observation and tests—leaving performance, maintainability, and migration trade-offs to human judgment.

Everything starts with writing down what must stay true as Laws, letting AI extract the facts needed to check them, and using mathematics to reason about diagnosis and repair without depending on reading every line.

## References

- [Rising Sea foundational paper (arXiv:2609.27638)](https://arxiv.org/abs/2609.27638)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2) (MIT License)
