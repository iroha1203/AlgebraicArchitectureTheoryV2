---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "The Mathematics of Software Change",
  "title": "The Mathematics of Software Change | iroha1203.dev",
  "description": "A reader's guide to the 285-page Rising Sea foundational paper (arXiv:2609.27638): how Algebraic Architecture Theory models consistency, migrations, and local-to-global reconstruction.",
  "dateStr": "2026-09-24",
  "tags": [
    "Paper",
    "AAT",
    "Rising Sea"
  ],
  "cover": "/assets/outreach/rising_sea_paper_guide_cover_1600x840.jpg",
  "ogImage": "/assets/outreach/rising_sea_paper_guide_cover_1600x840.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 138,
  "subtitle": "Exploring consistency, migration, and reconstruction through Algebraic Architecture Theory.",
  "relatedPapers": [
    "rising-sea"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/the-mathematics-of-software-change"
}
---

## Summary

- This article is a reader's guide to the 285-page foundational paper *[Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction](https://arxiv.org/abs/2609.27638)*.
- **AAT (Algebraic Architecture Theory)** represents architectural facts as **Atoms** and required invariants as equational **Laws**, placing consistency checking, summarization, migration comparison, change classification, and local-to-global reconstruction in one mathematical framework.
- Using a running example of migrating a three-service e-commerce system (Orders, Payments, Inventory), this guide walks through Chapters 1–8 and their main theorems.

## Introduction

As AI writes code faster, software engineering needs clearer grounds for deciding what must stay intact, what may change, and whether a whole system remains consistent. Across divided team designs, feature implementation, and live migrations, engineers repeatedly have to determine whether an update breaks another feature's assumptions, whether operations still work after a data migration, and whether separately designed services fit together.

**Algebraic Architecture Theory (AAT)** formalizes these questions mathematically. It provides a checkable way to state what must be preserved, how parts fit together, and how structures correspond before and after a change.

The foundations are collected in a newly published paper:

> [Foundations of Algebraic Architecture Theory: A Rising Sea of Geometry, Transport, Comparison, and Reconstruction](https://arxiv.org/abs/2609.27638)

The paper is 285 pages long for two reasons. First, because AAT is a newly developed theory, presenting individual results requires establishing the underlying objects, definitions, and assumptions together as a single self-contained system. Second, it serves as a reference document so subsequent papers and applications can cite definitions, theorems, and proofs rather than rebuilding the foundations each time.

## Five recurring questions in software development

Changing a data representation, extracting shared functionality, or splitting a service all raise the same structural questions: what survives the change, and how do the parts remain consistent? The paper organizes these into five questions.

1. **Can individually correct parts form a consistent whole? (Chapter 2)** Each part may satisfy its own rules while disagreeing with another part on shared data or assumptions. The question is what conditions and adjustments allow assembling a consistent whole.
2. **Can a summary reveal the same inconsistencies? (Chapter 3)** When summarizing a complex system or inspecting it at a coarser level, which values and relationships must remain so the diagnosis stays unchanged?
3. **Do different migration paths and task orders preserve the same behavior? (Chapters 4–5)** Migrating in one step versus in stages—or selecting design documents before versus after transporting a model—should preserve the operations and conditions that matter.
4. **When changes look identical on the surface, which ones preserve the required behavior? (Chapters 6–7)** Two changes can yield the same visible output while behaving differently under operations. We need conditions both to enumerate behavior-preserving candidates and to decide when visible output alone is enough to judge them.
5. **Can separate teams' designs determine the overall design and migration? (Chapter 8)** When design work is split across teams, what must each team specify and align on overlaps so that the whole structure and its global migration are determined?

## A running example: migrating an e-commerce system

Consider migrating an e-commerce system composed of three services:

| Service | Responsibility |
| --- | --- |
| Orders | Manage orders and shipping addresses; accept address changes and cancellations |
| Payments | Manage payment status; process payments and refunds |
| Inventory | Reserve items for orders; release reservations when orders are canceled |

All three services refer to the same order by its ID. Canceling a paid order requires updating the order status, issuing a refund, and releasing the inventory reservation.

Follow order 42: it ships to the customer's home, costs \$12.33, has been paid for, and has inventory reserved. Even as teams revise their data formats and internal processing, the system must still allow changing its shipping address and canceling it with the corresponding refund and reservation release.

## Chapter 1: Decide what to preserve, then build the model

Evaluating a change requires deciding first whether only the displayed shipping address must be preserved, or also address-update behavior and its independence from payment information. AAT begins by making the model's contents, operations, and required conditions explicit.

In this example, the model includes a state containing a shipping address and payment information, an operation that reads the address, and an operation that updates it.

AAT calls a typed basic fact—such as the existence of a component or a named operation—an **Atom**. For order 42, we can record Atoms such as:

| Kind | Example fact |
| --- | --- |
| Component | There is a component for order states |
| Component | There is a component for shipping addresses |
| Operation | There is a `read` operation taking an order state to its shipping address |
| Operation | There is an `update` operation taking an order state and an address to an updated order state |

We also specify how those operations must behave. A constraint expressed as an equation is called a **Law**.

Let $s$ be an order state and $a$ a shipping address. Write $\operatorname{read}(s)$ for the current address and $\operatorname{update}(s, a)$ for the state after setting the address to $a$.

Reading the address immediately after an update must return the supplied address:

$$
\operatorname{read}(\operatorname{update}(s, a)) = a
$$

Updating an order from a home address to a work address yields the work address on read—the standard getter/setter expectation.

Writing back the current address must leave the entire order state unchanged:

$$
\operatorname{update}(s, \operatorname{read}(s)) = s
$$

The right-hand side is the **entire order state**, not only the address. An operation that alters payment information when setting an already home-bound order to “home” again violates this Law. These equations are required to hold for every applicable order state $s$ and address $a$.

Expressing structures and constraints through Atoms and Laws keeps the analysis independent of any particular programming language or framework: different implementations share a common vocabulary for what components and operations exist and what they must satisfy.

### From software requirements to geometry

Let $x$ be the refund expected by Orders and $y$ the refund recorded by Payments. Requiring them to agree is the equation $x - y = 0$. The pairs $(x, y)$ satisfying it form a line in the plane. Checking a single order becomes studying the space of states permitted by the constraints.

The same approach scales to more values and constraints: represent states as variables, express requirements as equations, and study their solution spaces. This is the entry point from software descriptions to algebraic geometry. AAT also makes explicit how operations act on those states.

No single service holds the complete state of the e-commerce system. Orders holds cancellation status and the expected refund; Payments holds the refund amount; Inventory holds the reservation status. Treating these as parts linked by shared order IDs and amounts lets us ask whether **there exists a global state satisfying all conditions simultaneously**—moving from spot-checking individual orders to analyzing compatibility of the requirements themselves.

Chapter 1 establishes this foundation, turning facts into models equipped with operations, Laws, and part-to-part relationships.

## Chapter 2: Can the records fit together?

Suppose canceling an order refunds 80% of the purchase price. For order 42 (\$12.33):

```text
12.33 × 0.8 = 9.864 dollars
```

Actual payments must be rounded to cents. Suppose the revised services adopt different rules:

| Process | Rule | Value for order 42 |
| --- | --- | --- |
| Order storage | Store the purchase price | \$12.33 |
| Cancellation in Orders | Calculate 80% and round to two decimal places | \$9.86 |
| Refund reconciliation in Payments | Calculate exactly 80% using decimal arithmetic | \$9.864 |

Each process follows its own rule, yet they disagree by \$0.004—**a sub-cent rounding difference**.

Whether reconciliation succeeds depends on which changes are permitted:

| Allowed change | Result for order 42 |
| --- | --- |
| Leave both amounts and reconciliation rules unchanged | $9.86 \neq 9.864$ |
| Apply the same rounding rule during reconciliation | Both sides use $9.86$ |
| Record the rounding adjustment and include it in reconciliation | $9.86 + 0.004 = 9.864$ |

The third option keeps the difference explicit and accounts for it. Whether the system can be reconciled depends on the class of allowed repairs.

Shared order and amount data form an *overlap* between processes. Combining partial data consistently across overlaps is **gluing**, and a **sheaf** captures the relationship between reading local parts of a whole and uniquely assembling a whole from compatible local data.

### Pairwise agreement without global agreement

Apply the second repair so Payments also uses \$9.86; Orders and Payments now agree. Next, add a reconciliation ledger on the payment side and compare all three records: the cancellation record, the refund record, and the ledger.

Assign one adjustment to each record, used consistently in every comparison involving that record. Suppose two comparisons use rounded amounts while the third requires the ledger to absorb the difference from the unrounded amount:

| Records being compared | Required relationship between adjustments |
| --- | --- |
| Orders and Payments | $\text{Payments adjustment} - \text{Orders adjustment} = 0$ |
| Payments and Ledger | $\text{Ledger adjustment} - \text{Payments adjustment} = 0$ |
| Orders and Ledger | $\text{Ledger adjustment} - \text{Orders adjustment} = 0.004$ (dollars) |

Each constraint is satisfiable on its own. Adding the first two yields $\text{Ledger adjustment} - \text{Orders adjustment} = 0$, contradicting the third. **Every pair can be reconciled separately, but no single assignment satisfies all three.**

Following the comparisons around the loop Orders → Payments → Ledger → Orders traverses the Orders–Ledger comparison backward, giving the loop total $0 + 0 - 0.004 = -0.004$ dollars. Changing any record's adjustment cancels out around the loop, leaving this total invariant. Examples 2.19 and 2.27 in the paper analyze this kind of loop residual (with arbitrary adjustments and only pairwise comparison data, without a separate three-way comparison).

**Cohomology** quotients out differences removable by allowed adjustments and records what remains. Here, the loop residual is an obstruction that no allowed adjustment can clear. Changing the third comparison to use the rounded amount as well makes the loop total zero and lets all adjustments be $0$, but that alters a reconciliation rule rather than choosing adjustments under the fixed rules.

Chapter 2 specifies when this obstruction governs global assembly. For instance, adjusting an order record and then reading its shared refund amount must match adjusting the shared amount directly. When adjustments respect restriction in this way and states form a sheaf, the following are equivalent (Theorem 2.22):

- The obstruction is zero.
- The local states can be adjusted in the allowed ways and glued into a global state.

A nonzero obstruction means no global state exists under the fixed rules and allowed adjustments. When corrections exist, the corrected local data determines a unique whole, though the choice of corrections need not be unique.

## Chapter 3: Can a summary preserve the diagnosis?

When summarizing service records for review, omitting a street address and rounding a refund amount have different effects. Displaying both refunds for order 42 as \$9.86 erases the discrepancy.

### Preserving Law values versus preserving diagnosis

Chapter 3 fixes the Laws under inspection and their evaluation values (such as the difference between the two sides of an equation). Grouping states together exactly when all chosen Laws evaluate identically retains precisely the distinctions needed to preserve those evaluations (Theorem 3.4).

Evaluating Laws locally is still not enough to diagnose cross-part discrepancies. Retaining $9.86$ and $9.864$ is useless if amounts from different orders are compared by mistake; the link identifying both as refunds for order 42 must survive too.

The paper therefore gives preservation conditions covering which records are read, which pairs are compared, and how differences are computed before and after summarization. In the three-record example, this includes the comparison loop and the treatment of adjustments. When these conditions hold, diagnoses before and after summarization correspond one-to-one, and zero obstructions match zero obstructions (Theorem 3.17): summarization neither hides an existing obstruction nor fabricates a new one.

When the required values and comparison relations can be enumerated as finite data, the preservation condition itself is decidable by a finite computation: for Laws evaluable from both summaries, the criterion decides whether diagnosis is preserved for every finite selection of those Laws (Theorem 3.22 and Proposition 3.23).

Translating these mathematical preservation conditions into practical review workflows—reducing reading load without missing inconsistencies—remains future work.

## Chapters 4–5: Comparing migration paths and task order

Now consider a schema migration. The old version stores the address in a top-level `shipping_address` field; the new version places it in `shipping.address` inside a `shipping` object. An intermediate version using `shippingAddress` is already in production.

Compare migrating directly with chaining through the intermediate version:

| Route | Where the address is stored |
| --- | --- |
| Direct | `shipping_address` → `shipping.address` |
| Via the intermediate version | `shipping_address` → `shippingAddress` → `shipping.address` |

Order 42 must keep the same address along either route, and address updates must move to the new field while continuing to leave payment information untouched.

### The continuation from the intermediate model is uniquely determined

Chapter 4 constructs **transport**: carrying operations, Laws, and relationships between parts together along a change satisfying conditions that include a one-to-one correspondence on extracted Atoms.

Fix the overall migration from old to new and the underlying schema mappings old → intermediate → new. Transporting the old structure to the intermediate version leaves **exactly one migration from the transported intermediate model to the new model that realizes the specified overall migration** (Theorems 4.5 and 4.11).

Although introducing an intermediate version might appear to add degrees of freedom, constructing it via transport leaves no arbitrary choice for the compatible continuation. The factorization preserves modeled operations and Laws, not just field locations. Uniqueness applies to the migration between mathematical models, not to the source-code implementation.

A model transported directly to `shipping.address` and one transported via `shippingAddress` are connected by a reversible, structure-preserving correspondence. With further intermediate stages, comparing stage by stage or in grouped steps yields the same final correspondence (Theorem 4.15).

Independently written migrations can still disagree—for example, if one swaps shipping and billing addresses. For a finite collection of paths, the paper shows that transformations can be reselected to satisfy all specified comparisons if and only if the obstruction to their agreement vanishes (Theorem 4.23).

### Consolidating documents need not lose structure

Next, consider selecting design documents to review. Suppose separate old web and mobile app cancellation specifications both map to a single shared cancellation specification in the new design:

| Old document | Corresponding new document |
| --- | --- |
| Web cancellation specification | Shared cancellation specification |
| App cancellation specification | Shared cancellation specification |
| Address-change specification | Address-change specification |

Once two documents map to one, the new document name no longer indicates whether an origin was web or app. Yet if both cancellation specifications yield the same Atoms, operations, and Laws, losing document provenance need not lose model structure. The paper shows that **even when the mapping of source documents is not invertible, models built over a selected document can still be linked by a reversible, structure-preserving correspondence** (Proposition 5.8 and Example 5.9). What is recovered is the structure of types, operations, and Laws, not document history.

Selecting the shared cancellation specification on the new side requires selecting both the web and app specifications on the old side so that the scopes match.

Chapter 5 formalizes corresponding source pairs and compares two task orders:

- Select the old web and app cancellation specifications, build the model over them, and transport it to the new version.
- Transport the old structure to the new version, then read the structure over the shared cancellation specification.

Under the required conditions on source mappings, extracted Atoms, operations, and Laws, both routes produce models related by a reversible, structure-preserving correspondence (Theorem 5.11). Separating document consolidation from structure preservation explains why different task orders can still preserve the same operations and Laws.

## Chapters 6–7: What remains after omitting information

### Remaining structures can still correspond reversibly

To focus on shipping addresses and their updates, set every payment code in the comparison data to “unset.” Addresses can still be read and updated, but whether the original payment code was $1$ or $2$ cannot be recovered.

Applying this step twice has the same effect as applying it once (**idempotence**). The paper calls putting objects into a standard form while preserving required structure **normalization** (distinct from database normalization).

For order 42, setting payment information to “unset” and matching `shipping_address` with `shipping.address` ensures that updating the old address to work corresponds to updating the new address to work. Even though payment data is lost, addresses and their updates still correspond in both directions.

Chapter 6 constructs an idempotent normalization of the full structure under conditions preserving operations, Law evaluation values, and required data (Theorem 6.14). The comparison studied here factors into transporting structure followed by normalizing to drop selected information.

Even when information is discarded irreversibly, **the remaining structures can still admit a reversible correspondence** (Theorem 6.12): defining normalizations compatibly with an invertible correspondence makes the remaining parts isomorphic. By contrast, the resulting comparison is invertible on the original full structures if and only if normalization changes nothing (Theorem 6.16), making exact preservation explicit.

### Matching display does not imply matching update behavior

Chapter 7 returns to migrating the complete order. Agreement on addresses after dropping payment data does not guarantee that a full-order migration is valid.

Abbreviate addresses to “home” and “work” and track the internal payment code. In both systems, editing the address leaves payment information unchanged. Suppose a migration converts payment codes differently depending on the address:

| Before migration | After migration |
| --- | --- |
| Address: home; payment code: $1$ | Address: home; payment code: $1$ |
| Address: work; payment code: $1$ | Address: work; payment code: **$2$** |

Starting from (home, code $1$), compare the order of migration and address update:

1. **Migrate, then update.** The home order migrates with code $1$; updating its address yields **(work, code $1$)**.
2. **Update, then migrate.** Updating the old address to work first causes it to migrate as a work order, yielding **(work, code $2$)**.

The displayed address matches, but the payment code disagrees. The requirement is that **migrating and updating commute**, producing the same order state in either order.

### Four candidates narrow to two

Restrict addresses to home and work, and payment codes to $0, 1, 2$. Keep $0$ fixed as the “unset” value from Chapter 6, and allow codes $1$ and $2$ either to stay fixed or to be swapped:

| Candidate | Home orders | Work orders | Preserves address updates? |
| --- | --- | --- | --- |
| A | Keep codes unchanged | Keep codes unchanged | Yes |
| B | Keep codes unchanged | Swap $1$ and $2$ | No |
| C | Swap $1$ and $2$ | Keep codes unchanged | No |
| D | Swap $1$ and $2$ | Swap $1$ and $2$ | Yes |

All four preserve the displayed address and the unset value, but only A and D preserve updates. Because updates move between home and work, both must use the same code mapping. D is valid because it relabels codes consistently; if code $1$ must remain literally $1$, that must be stated as an additional Law.

Chapter 7 generalizes this for systems whose operations preserve internal state. Viewing visible states as vertices and operation transitions as edges, each connected component must choose one consistent bijective relabeling of internal states, while distinct components may choose independently. **These choices classify all such operation-preserving changes** (Theorem 7.24), and in the finite case determine their exact count. The four-candidate example is based on Example 7.28.

### Judging a candidate versus constructing one

Display alone cannot distinguish A from B: composing A with “swap $1$ and $2$ only for work orders” produces B, leaving display unchanged while breaking update preservation.

In general, observation alone can decide acceptability if and only if invisible modifications leave acceptability unchanged (Theorem 7.9).

Constructing an acceptable candidate is a different task. Starting from A and composing with “swap $1$ and $2$ for both home and work” produces D, another valid candidate. The paper shows how to lift a migration of normalized models by supplying compatible mappings for the omitted data—here, extending an address-only migration with a payment-code mapping—constructing one valid migration and describing all others from it (Theorems 7.19 and 7.21).

This requires an invertible, structure-preserving comparison between the original models, and a common representation of the normalization and its associated data on both sides. Constructing valid candidates with that structure is distinct from judging an arbitrary candidate from display alone.

## Chapter 8: Building the whole from separate teams' designs

Finally, divide the design and migration specification across three teams:

| Team | What it designs | What must agree with other teams |
| --- | --- | --- |
| Orders | Order types and states, cancellation operations, old-to-new mappings | Order IDs and conditions for completed cancellation |
| Payments | Payment and refund types and amounts, refund operations, old-to-new mappings | References to the same order, refund amounts, rounding rules |
| Inventory | Product and reservation types and states, release operations, old-to-new mappings | References to the same order and reservation release on cancellation |

Matching order IDs alone is not enough. Under the Law that a cancellation is complete only when the required refund is issued and the inventory reservation is released, mapping order 42 to the same new order while mapping its states to “cancellation complete,” “refunded,” and “still reserved” violates the Law.

Operations must align as well: releasing a reservation in the old system and then migrating must match migrating first and performing the corresponding release in the new system. Each team specifies its types, values, operations, Laws, and overlap mappings.

The paper's main result, the **local reconstruction theorem**, shows that **the global structure can be assembled from local descriptions without assuming a completed whole in advance**. Given separate compatible descriptions covering shared data, operations, Laws, and required structure, two conclusions follow:

1. **The global structure is recovered up to isomorphism.** Names or representations may differ, but objects, operations, and structure correspond reversibly.
2. **Once old and new structures are fixed, compatible local migrations determine a unique structure-preserving global migration.** No two distinct global migrations can agree on every specified part.

Whereas Chapter 2 examined whether amounts and reconciliation rules fit together, Chapter 8 assembles data types, operations, and migrations themselves. The theorem requires complete local descriptions—types, values, operations, Laws, and readings from parts—agreeing on overlaps. The main statement is Theorem 8.18, and Section 8.6 applies it to designs divided among teams.

## Answers to the five questions

Following the e-commerce example yields five concrete answers:

1. **Can individually correct parts form a consistent whole?** Following each service's own rule left order 42's refunds inconsistent. Under the theorem's hypotheses, the existence of allowed corrections reconciling the whole is equivalent to the gluing obstruction vanishing.
2. **Can a summary reveal the same inconsistencies?** Rounding away digits hides a discrepancy, and dropping the order link loses the comparison partner. The paper states conditions preserving diagnosis across values and relations, plus a finite decision criterion.
3. **Do different migration paths and task orders preserve the same behavior?** Direct versus staged migrations, and selecting cancellation specifications before versus after transport, can be compared coherently under structure- and source-preservation conditions; disagreements across specified paths appear as obstructions.
4. **When changes look identical on the surface, which ones preserve the required behavior?** Display could not separate the four payment-code mappings, while update behavior narrowed them to two. The paper separates classifying and constructing valid changes from deciding acceptability by observation alone.
5. **Can separate teams' designs determine the overall design and migration?** When Orders, Payments, and Inventory provide the required types, operations, shared references, and completion Laws compatibly, the whole structure is determined up to isomorphism and the global migration between fixed structures is unique.

## Next steps

The title *Rising Sea* reflects the goal of building a common theory wide enough to bring individual architectural problems within reach. This paper lays the mathematical foundations connecting consistency diagnosis, migration comparison, and local-to-global reconstruction.

The next phase is extracting structures and Laws from real codebases and specifications, testing scalability, and evaluating how the framework supports engineering review in practice—providing checkable grounds for what a change preserves as AI accelerates software development.

## References

- [Paper on arXiv (arXiv:2609.27638)](https://arxiv.org/abs/2609.27638) (PDF and HTML versions. Section headings here follow the paper's chapters, grouping Chapters 4–5 and 6–7. The four address-update candidates appear in Example 7.28 of Section 7.8; team-divided reconstruction is in Section 8.6; Lean declaration mappings and verification procedures are in Appendices A and B.)
- Repository: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2) (MIT License)
