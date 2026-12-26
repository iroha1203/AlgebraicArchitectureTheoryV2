---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "ArchSig: A Tool That Asks Why, Not How",
  "title": "ArchSig: A Tool That Asks Why, Not How | iroha1203.dev",
  "description": "ArchSig examines why software works—how Laws and Atoms reveal shared structures, explain design choices, and connect everyday codebases to mathematics.",
  "dateStr": "2026-11-08",
  "tags": [
    "ArchSig",
    "Design",
    "Philosophy"
  ],
  "cover": "/assets/outreach/archsig_asks_why_cover.jpg",
  "ogImage": "/assets/outreach/archsig_asks_why_cover.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 132,
  "hashnodeUrl": "https://blog.iroha1203.dev/archsig-a-tool-that-asks-why-not-how"
}
---

Formal methods, testing techniques, and type checking already provide strong ways to verify software. If verification alone is the goal, those are the right tools to start with.

This article focuses on *why* rather than *how*: what makes it possible for a software system to satisfy a given property. I am building ArchSig to investigate that question.

## Understanding why properties hold

To study these questions mathematically, I am developing **Algebraic Architecture Theory (AAT)**. AAT represents architectural facts, operations, and desired properties in a mathematical framework to analyze when properties hold and how parts relate to the whole.

ArchSig implements this framework. Given a set of properties to preserve and facts observed from source code, it computes which candidate changes satisfy the requirements and how those candidates relate to one another.

Finding one working implementation still leaves structural questions open: which choices were mandatory, which alternatives also work, and what becomes impossible if a particular module cannot be modified. Comparing candidates provides a direct way to answer them.

## Asking why with ArchSig

To see what ArchSig can tell us in practice, we ran an experiment on Saleor, an open-source e-commerce platform.

The task was to release funds left behind when a checkout never becomes an order. Funds should be released only after more than six hours have passed since the last update to the checkout and to every related transaction, without interfering with normal order processing.

Checking elapsed time looks straightforward, but an order can progress while the release job is waiting, and a request to a payment gateway can leave its outcome uncertain. Deciding whether to release funds depends on order and payment state as well as timestamps.

In AAT, a **Law** expresses a property to preserve—generalizing specifications, conventions, and design rules. An **Atom** is a typed fact visible through that Law. Here "typed" means recording what the fact is about and what kind of fact it is, not only its raw value.

For example, suppose checkout $C$ has one related transaction $T$. Choose the Law "more than six hours have passed since the last update to each," and read the following facts as Atoms:

| Fact read as an Atom | Type and subject of the fact |
| --- | --- |
| Transaction $T$ belongs to checkout $C$ | Relationship between a transaction and a checkout |
| Checkout $C$ was last updated at 11 a.m. | Checkout update time |
| Transaction $T$ was last updated at 1 p.m. | Transaction update time |

At 6 p.m. that day, seven hours have passed since the checkout update, but only five since the transaction update. The time condition does not yet permit release; with no further updates, it becomes satisfied after 7 p.m.

The raw values "11 a.m." and "1 p.m." are not enough on their own. We also need to know which entity was updated and which transaction belongs to which checkout. The Law determines which facts must be observed.

In the experiment, observation and design agents read the codebase and prepared the Atoms, Laws, and candidate changes, including concurrency options such as row locking. ArchSig computed which combinations satisfied the Laws, what information was sufficient for evaluation, and how local choices corresponded to whole designs. All solution counts below are relative to that declared candidate family and Law set.

## Why a wider change scope admits solutions

Suppose the release process checks that funds have not been used for an order, and the order completes immediately afterward. Acting on the stale check can interfere with that order.

Preventing this race requires both sides to coordinate their decisions and updates. With row locking, both lock the same checkout row; with version checking, both check and advance the version. Because our candidate family did not include bridges between different protocols, we expressed the requirement as a Law: the release, order, and payment flows must use the same concurrency protocol.

We used ArchSig to test how wide the change scope had to be and which choices remained open:

- Allowing changes only to the periodic release job (`task`) yielded zero solutions.
- Adding the payment processing code (`payment`) to the change scope still yielded zero solutions.
- Opening the boundary shared with order processing produced eight solutions.

The eight solutions differed along three binary choices:

| Design choice | Option 1 | Option 2 |
| --- | --- | --- |
| Coordinate orders, payments, and release | Lock the same checkout row | Check a version and commit only on a match |
| Store release requests and outcomes | Extend the existing event journal | Use a dedicated record |
| Handle a checkout with unresolved funds | Retain it without deleting it | Save recovery information before deleting it |

Two options per choice give $2 \times 2 \times 2 = 8$ combinations. Both "row lock, dedicated record, retain the checkout" and "version check, event journal, save recovery information and delete" satisfied all Laws. We selected the former for implementation simplicity and ease of handling recovery state.

All eight designs also shared mandatory requirements: adopting a common concurrency protocol, recording update timestamps when changes arrive, and withholding retries for uncertain requests until evidence of the outcome is available. The experiment did not assume that the external payment service executes repeated requests exactly once.

The requirements separated what was fixed from what remained open, and that remaining design freedom appeared as the eight valid solutions.

## Do local choices determine the whole?

We next checked whether parts could be designed independently and combined into a whole.

Call a design for one module a *local design*. In this candidate family, the checkout side chose a concurrency protocol and a deletion policy, while the payment side chose a concurrency protocol and a storage layout. Each side had four valid local designs.

Pairing them freely gives 16 combinations, but pairing row locking on the checkout side with version checking on the payment side violates the shared-protocol Law. Requiring agreement left four row-lock pairs and four version-check pairs—8 compatible pairs in total, each corresponding to a unique whole design.

The result showed that once the shared protocol agreed, local choices determined the whole uniquely. To see how change scope, sufficient information, and part-to-whole assembly connect, we turn to the underlying mathematics.

## The mathematics behind the answers

### What a Law constrains and what it leaves free

Let $r$ be the release process's concurrency protocol and $c$ the order process's protocol. The conditions we imposed include:

$$
r \ne \text{uncoordinated}, \qquad c = r.
$$

If the order side is fixed as uncoordinated, matching it forces the release side to be uncoordinated as well, contradicting $r \ne \text{uncoordinated}$. That is why allowing edits only to `task` or `payment` produced no solutions.

Viewing $(r, c)$ as coordinates, the points satisfying $c = r$ lie on the diagonal. Excluding the uncoordinated option leaves two points: "both use row locks" and "both use version checks." Neither lies in the region where the order side stays uncoordinated. The region allowed by the Laws does not intersect the region allowed by the change scope. Framing it this way distinguishes cases where the Laws have no solution at all from cases where solutions exist outside the permitted edit boundary.

Once the order side can also change, both sides can adopt a common protocol. The Law collapses two independent choices into one shared choice, narrowing the candidate set while fixing the relationship between them.

My AAT paper, [*Rising Sea*](https://arxiv.org/abs/2609.27638), illustrates this with two synchronized values. Starting from independent variables $u$ and $v$, imposing the Law $v - u = 0$ makes $u$ determine $v$. Algebraically, taking the quotient of the two-variable polynomial ring by this relation yields a ring isomorphic to the one-variable polynomial ring:

$$
k[u, v]/(v - u) \cong k[u].
$$

Here $k$ is the coefficient field, $/(v - u)$ imposes the relation $v - u = 0$, and $\cong$ denotes ring isomorphism. Geometrically, the solution space moves from a plane with two free coordinates to a line with one shared value.

Saleor's protocols are discrete rather than numerical, but the structure is the same: one shared protocol choice plus two independent choices for storage and deletion yield $2 \times 2 \times 2 = 8$ designs.

More generally, Laws are expressed as equations whose common zero locus forms the solution space. Connecting this space to software requires each equation's evaluation to match the Law's residual (the difference $v - u$ in the synchronization example). The paper establishes this correspondence along with conditions for gluing local presentations, linking Law satisfaction directly to the geometry of solutions.

### What prevents parts from forming a whole

All eight designs satisfy the Laws, yet they differ in protocol and storage choices. If the checkout and payment sides each report only "my local Laws hold," that is not enough to know whether they chose the same protocol. Assembling the whole requires retaining the shared protocol choice alongside pass/fail status: information sufficient to check a Law locally is not always sufficient to assemble a global design.

In Saleor, once the protocols agreed, the checkout side's deletion policy and the payment side's storage layout combined into a unique whole design. Assembling a whole from compatible local designs is called *gluing*.

When local designs disagree, local corrections do not always resolve the mismatch. Following the cycle example in the paper, consider three services $A, B, C$ with conversion rules between their reference levels on pairwise connections, and no single region comparing all three at once. Suppose $A \to B$ adds $+1$, while $B \to C$ and $C \to A$ add $0$. Going once around the cycle shifts the value by $+1$.

Adjusting any service's local reference level shifts both of its adjacent connections by opposite amounts, so the sum around the cycle never changes. No choice of local reference levels can make all three offsets $0$ simultaneously.

Grouping mismatches that can be transformed into one another by local corrections produces an equivalence class called an *obstruction class*. In this example, the cycle sum distinguishes the classes. Mathematically, these classes live in the first Čech cohomology group $H^1$. This separates mismatches removable by permitted local corrections from mismatches that are structural to the connections themselves.

### Why a vanishing obstruction allows a repair

Deriving a global state from a vanishing obstruction relies on explicit conditions on corrections and gluing.

The paper considers settings where differences between local states and their corrections form abelian groups, with a unique correction taking any local state to any other. Corrections must commute with restriction to smaller regions, and local states agreeing on overlaps must glue into a unique whole (the *sheaf condition*).

Under these conditions, if $[g]$ denotes the obstruction class defined by the overlap differences, then:

$$
[g] = 0
\quad\Longleftrightarrow\quad
\text{the local states can be corrected and glued into a global state}.
$$

If the three-service cycle instead has offsets $+1$ from $A$ to $B$, $0$ from $B$ to $C$, and $-1$ from $C$ to $A$, the cycle sum is $0$. Subtracting $1$ from the reference levels of both $B$ and $C$ aligns all three connections, turning $[g] = 0$ into a concrete correction.

Adding the same constant to $A, B, C$ afterward preserves agreement: the differences are fixed while the global baseline remains free. Existence of a repair does not imply uniqueness of the repair; what gluing makes unique is the global state once the corrected local states are fixed.

Connecting algebraic corrections to software repairs requires matching them with permitted edits. The paper constructs a calculus of differences and corrections from allowed repair operations modulo equivalent effects, and states conditions under which it matches the equation side while preserving composition, restriction, and obstruction classes. When the repair states themselves form a sheaf, a vanishing algebraic obstruction is equivalent to the existence of a global repair.

Conversely, dropping one of the three connections from observation makes the cycle offset disappear without removing the underlying mismatch. The same output—"nothing detected"—can mean either that a repair succeeded or that observation was too coarse.

To distinguish the two, we ask when changing the granularity of observation preserves the obstruction. In the paper's refinement example, splitting one region into two introduces an internal offset that can be corrected while preserving the cycle sum. *Atlas diagnostic invariance* formalizes the conditions on Law evaluations, overlaps, and correction correspondences under which a diagnosis remains invariant under such refinement or coarsening.

### Three whys from one structure

In the Saleor experiment, widening the change scope produced solutions because the order side could now adopt the shared protocol required by the Law. Eight designs remained because the shared protocol, storage layout, and deletion policy each offered two valid options. Local designs determined the whole because, once the shared protocol agreed, the remaining choices did not constrain each other.

All three answers come from the same relationship between candidates and Laws. Fixing everything outside the change scope tests feasibility; collecting all satisfying candidates reveals design freedom; restricting solutions to parts and comparing overlaps determines when parts glue into a whole. Change scope, design freedom, and part-to-whole assembly are three readings of one underlying structure. That connection is what ArchSig is built to investigate.

## Where AAT meets formal methods

[Alloy](https://alloytools.org/spec.html) explores models and counterexamples from relations and constraints, while [TLA+](https://lamport.azurewebsites.net/tla/book.html) checks and proves properties over state transitions. Both help explain why a property holds or fails.

ArchSig focuses on the relationships among candidates: in the Saleor example, how a single shared-protocol Law simultaneously governed change scope, shared interface information, and local-to-global assembly.

To connect AAT to an implementation, facts relevant to the Laws are extracted from source code as Atoms, retaining source references so the correspondence between model and code stays auditable. Extraction depends on the implementation stack, but AAT's theory is independent of programming languages and frameworks. Whenever a shared structure satisfies a theorem's hypotheses, the same theorem applies across implementations.

This line of work connects to Goguen and Burstall's [institutions](https://courses.grainger.illinois.edu/cs522/sp2016/InstitutionsAbstractModelTheory.pdf) for relating specifications and models, and to Goguen's [sheaf semantics](https://ncatlab.org/nlab/files/Goguen-SheafSemantics.pdf) for deriving global behavior from local descriptions. The AAT paper discusses these connections in detail.

## Closing

Starting from eight valid designs in Saleor, ArchSig linked change scope, sufficient observation, and local-to-global assembly within one calculation. Using Laws and Atoms to understand what separates feasible designs from infeasible ones—and what freedom remains—is the goal behind ArchSig.

## References

- [AAT Repository](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2)
- [*Rising Sea* Paper (arXiv:2609.27638)](https://arxiv.org/abs/2609.27638)
