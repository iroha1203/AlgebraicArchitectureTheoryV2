---json
{
  "layout": "blog-post.njk",
  "lang": "en",
  "articleTitle": "Ariadne: The Mathematics of Refactoring in the Age of AI",
  "title": "Ariadne: The Mathematics of Refactoring in the Age of AI | iroha1203.dev",
  "description": "Relative repair (Ariadne) and the mathematics of AI-era refactoring: what can change within a permitted scope, when repair exists, and what observations uniquely determine a repair.",
  "dateStr": "2026-10-04",
  "tags": [
    "AAT",
    "Ariadne",
    "Refactoring"
  ],
  "cover": "/assets/outreach/ariadne_repair_observation_cover_1600x840.jpg",
  "ogImage": "/assets/outreach/ariadne_repair_observation_cover_1600x840.jpg",
  "ogImageWidth": 1600,
  "ogImageHeight": 840,
  "katex": true,
  "order": 136,
  "relatedPapers": [
    "shigure"
  ],
  "hashnodeUrl": "https://blog.iroha1203.dev/ariadne-the-mathematics-of-refactoring-in-the-age-of-ai"
}
---

## Summary

- This article introduces the **Ariadne Boundary Repair Theorem**—which determines whether a repair exists within a permitted change scope, what repairs are available, and what obstructs repair when none exists—and **repair–observation duality**, which characterizes the minimum observations needed to produce a concrete repair.
- A hand-calculable model over the finite field $\mathbb{F}_3$ shows how holonomy (how corrections transport around loops) changes which operations must be permitted to change.
- Deciding that a repair exists can require $0$ observations even when returning a concrete numerical repair requires $2$ observations.

## 1. Translate a status label, lose a return button

A request to “add multilingual support to the site” sounds routine: add translation files and switch display strings. Yet switching the UI to English makes the return button disappear because business logic was matching directly against a Japanese display string.

Consider a fictional order-management system where an AI agent handles most changes. The initial implementation displayed the status directly (`"発送済み"` means “Shipped”):

```ts
const order = { status: "発送済み" };
statusElement.textContent = order.status;
```

Next comes a simplified business rule: show the return button for shipped orders. The developer asks the AI agent to “keep the diff small and follow existing patterns,” verifies that the button appears on screen, and does not read the generated code closely. The agent reuses the display string directly:

```ts
const canReturn = order.status === "発送済み";
returnButton.hidden = !canReturn;
```

Later, the agent follows the same pattern in the return API's eligibility check and in a batch job selecting returnable orders. Each change satisfies its local requirement, so the spread of Japanese-string dependencies goes unnoticed.

When multilingual support translates `status` before passing the order to the view, the English view receives `"Shipped"`:

```ts
const orderForView = { ...order, status: "Shipped" };

// The existing UI condition expects the Japanese string.
const canReturn = orderForView.status === "発送済み"; // false
```

Updating only the UI check leaves the same assumption in the API and batch job. Changing the source value to English affects those checks and existing API consumers.

The target design separates an internal status ID from display labels:

```ts
type StatusId = "pending" | "shipped";
type Order = { statusId: StatusId };

const labels = {
  ja: { pending: "未発送", shipped: "発送済み" },
  en: { pending: "Pending", shipped: "Shipped" },
};

function canReturn(order: Order): boolean {
  return order.statusId === "shipped";
}

function statusLabel(order: Order, locale: "ja" | "en"): string {
  return labels[locale][order.statusId];
}

// Preserve the representation expected by existing API consumers.
function toLegacyApi(order: Order): { status: string } {
  return { status: labels.ja[order.statusId] };
}
```

Internally, `"shipped"` is a stable identifier; renaming the English label to `"Dispatched"` leaves return eligibility unchanged. At the legacy API boundary, a conversion restores the Japanese label expected by existing consumers.

Reaching this design requires coordinating data creation, business checks, display formatting, and API conversion. Whether a valid refactoring exists depends on whether changes are limited to the UI or also permitted in internal state representation and API conversion.

Reading every line of AI-generated code does not scale. **Algebraic Architecture Theory (AAT)** models operations and the **Laws** they must satisfy as mathematical objects so that preservation of requirements can be checked without rereading the entire codebase.

## 2. Adding change permissions to “can we fix it?”

Three elements make the refactoring problem precise:

| What to specify | In the multilingual example |
| --- | --- |
| What must stay the same | Return eligibility and the values returned by the existing API |
| What may change | Internal status representation, business checks, and display/API conversions |
| What must agree | Return decisions across display languages, and the order state read by legacy API consumers |

With identical requirements, repair may be impossible under a narrow permission scope and possible under a broader one. The **Ariadne Boundary Repair Theorem** studies whether permitted changes can satisfy the required Laws while preserving a fixed part, centered on models where corrections are computed linearly over a finite field.

To see the mechanics directly, we can analyze a small model of reversible operations on three values where every operation and correction can be calculated by hand.

## 3. A three-value model of what needs to change

### Operations over the finite field $\mathbb{F}_3$

Take the values $0, 1, 2$ with arithmetic modulo $3$, so $2 + 1 = 0$ and $1 - 2 = 2$. This is the finite field $\mathbb{F}_3$.

Let $p$ be a location holding a value $t \in \mathbb{F}_3$. Fix two target operations—“add $x$” and “add $y$” ($x, y \in \mathbb{F}_3$):

$$
r_x(t) = t + x, \qquad r_y(t) = t + y.
$$

These two operations must stay fixed during repair. Four other operations are available for adjustment:

| Operation | Transformation | When may it change? |
| --- | --- | --- |
| $e_u$ | $t \mapsto t + u$ | Always |
| $a_h$ | $t \mapsto -t + h$ | Always |
| $b_z$ | $t \mapsto t + z$ | Only if changes to $b$ are permitted |
| $c_v$ | $t \mapsto t + v$ | Only if changes to $c$ are permitted |

The subscripts $u, h, z, v \in \mathbb{F}_3$ are correction values, initially all $0$. If $b$ may not change, $z = 0$; if $c$ may not change, $v = 0$. Repair adjusts only the additive terms, keeping the sign reversal in $a_h$ intact.

### Holonomy: what remains after a loop

Following arrows around a closed path returns to the same location $p$, but can leave a nontrivial transformation on its state. This loop transformation is called **holonomy**.

Here $a_h$ is a single arrow looping from $p$ to $p$. For $h = 0$, $a_0(t) = -t$ fixes $0$ and swaps $1$ and $2$. It also flips the sign of any correction applied before it:

$$
a_h(t + z) = -(t + z) + h = a_h(t) - z.
$$

Adding $z$ before $a_h$ corresponds to subtracting $z$ afterward. This propagation of a correction along an operation is called **transport**. Around this loop, the holonomy acting on corrections is multiplication by $-1$.

![Holonomy and correction transport: a_0 swaps 1 and 2, and adding 1 before the operation corresponds to subtracting 1 afterward.](../../../assets/outreach/ariadne_repair_observation/holonomy_illustrated_en.png)

*Top: returning to the same location swaps $1$ and $2$. Bottom: $+1$ before the operation corresponds to $-1$ afterward. All arithmetic is modulo $3$.*

### Turning required behavior into repair equations

Two operation sequences must match the fixed targets:

| Execution order, left to right | Required result |
| --- | --- |
| $b_z \to e_u$ | $t + x$, matching $r_x$ |
| $c_v \to a_h \to b_z \to a_h \to e_u$ | $t + y$, matching $r_y$ |

The first sequence adds $z$ then $u$, matching $r_x$ when $u + z = x$.

In the second sequence, the middle segment $a_h \circ b_z \circ a_h$ evaluates to

$$
\begin{aligned}
a_h\bigl(b_z(a_h(t))\bigr)
&= -(-t + h + z) + h \\
&= t - z.
\end{aligned}
$$

The two copies of $h$ cancel, and $z$ flips sign. Including $v$ before and $u$ after gives $t + u - z + v$.

Both sequences match their targets for all inputs $t$ if and only if

$$
\boxed{u + z = x, \qquad u - z + v = y.}
$$

### Which change permissions allow repair

If neither $b$ nor $c$ may change, then $z = v = 0$, reducing the system to $u = x$ and $u = y$. Although $e$ and $a$ may always change, $h$ drops out and $u$ shifts both equations equally. **A repair exists if and only if $x = y$.**

Allowing changes to $c$ keeps $z = 0$ and solves both equations with $u = x$ and $v = y - x$.

Allowing changes to $b$ also suffices. Writing $d = y - x$, subtracting the two equations gives $d = z + v$ (since $-2 = 1$ in $\mathbb{F}_3$). With $c$ fixed ($v = 0$), setting $z = d$ and $u = x - d$ solves the system.

| Additional operations permitted to change | When is repair possible? |
| --- | --- |
| Neither | Only when $x = y$ |
| $b$ | For every $x, y$ |
| $c$ | For every $x, y$ |
| Both $b$ and $c$ | For every $x, y$ |

![With neither optional operation permitted, only the three diagonal pairs are reachable. Allowing changes to b makes all nine pairs reachable.](../../../assets/outreach/ariadne_repair_observation/repair_scope_illustrated_en.png)

*Each point is a pair $(x, y)$. The target $(0, 1)$ is unreachable with neither optional operation permitted, and reachable when $b$ may change. There are no intermediate values between these points.*

When $x \neq y$, permitting only $b$ or only $c$ gives an **inclusion-minimal** repairable scope: removing any permission makes repair impossible.

An inclusion-minimal permission scope does not necessarily minimize the number of edited operations. For $(x, y) = (0, 1)$ with $h = 0$:

- Using $b$ sets $u = 2, z = 1$, modifying two operations ($e$ and $b$).
- Using $c$ sets $v = 1$, modifying only one operation ($c$).

All other corrections are $0$. Minimal permission scope and minimum patch size are distinct notions.

### Same graph, different operations, different repair scope

Replace $a_h(t) = -t + h$ with $a_h(t) = t + h$, keeping the same arrows and permissions while changing correction transport from $-1$ to $1$.

The two additions of $h$ now accumulate rather than cancel. The difference between the targets becomes $d = 2h + v$, which $h$ alone can match: as $h$ runs over $0, 1, 2$, $2h$ runs over $0, 2, 1$. No additional permission to change $b$ or $c$ is required. **By changing how corrections propagate, holonomy affects which operations need permission to change.**

## 4. Ariadne: combining local conditions to repair the whole

Scaling this to larger networks requires assembling local repair conditions. In the example above, one component can hold $u + z = x$ while another holds $u - z + v = y$; their shared variables $u, z$ must agree when combined. Although $h$ does not appear in the shared equations, each component still retains the local data needed to reconstruct $a_h$.

The **Ariadne Boundary Repair Theorem** constructs these local representations and glues them into global repairs. From one construction, it answers for every permitted change scope whether a repair exists, what repairs are available, and what obstructs repair when none exists, while mapping numerical corrections back to the original operations. The name references Ariadne's thread from Greek mythology, tracing a path through interdependent operations.

### Quotient spaces and evidence of impossibility

With neither $b$ nor $c$ permitted, the only reachable right-hand sides are $(u, u)$, whose components differ by $0$. The target $(0, 1)$ has difference $1$, proving impossibility without exhaustive search.

Grouping pairs that differ by a permitted correction puts $(0, 1), (1, 2), (2, 0)$ into the class of difference $1$ and the reachable pairs $(0, 0), (1, 1), (2, 2)$ into the class of difference $0$. A **quotient space** identifies differences removable by permitted corrections and keeps what remains—here, the residual $y - x$.

In larger finite linear models, the same quotient identifies whether an unremovable discrepancy remains. When repair is impossible, a linear functional witnesses a difference that no permitted correction can eliminate, so the repair calculation directly produces an impossibility certificate. Mathematically, this rests on **relative cohomology** (encoding the fixed boundary) and gluing repairs across shared interfaces.

## 5. Deciding existence versus producing a concrete repair

Now return to the original network with $a_h(t) = -t + h$, where the structure and equations are known but $x$ and $y$ are unknown. Only two observations are permitted:

$$
r_x(0) = x, \qquad r_y(0) = y.
$$

Each evaluation at $0$ costs one query; other computation is free. A *numerical repair* must return four concrete values $(u, h, z, v)$.

### Zero queries for “yes,” two queries for a concrete repair

Permit changes to $c$ and keep $b$ fixed ($z = 0$). Because a repair exists for every $x, y$, deciding feasibility takes $0$ queries—the answer is always “yes.”

Returning a concrete repair is different. The formula $(u, h, z, v) = (x, 0, 0, y - x)$ still contains unknowns; outputting four numbers requires learning both $x$ and $y$.

![Observations reduce nine possible inputs to three after learning x = 0, then to one after learning y = 1. Every input is repairable, but they require different numerical corrections.](../../../assets/outreach/ariadne_repair_observation/observations_illustrated_en.png)

*Changes to $c$ are permitted. Each observation narrows the possible inputs. All admit a repair, but they do not share a single numerical correction.*

One query is insufficient: after learning $x = 0$, three values of $y$ remain possible, each requiring a different $v$. No alternative repair avoids this, because any concrete tuple $(u, h, z, v)$ uniquely determines $(x, y)$ via $u + z = x$ and $u - z + v = y$. Querying $y$ first leaves the same ambiguity in $x$. Thus the optimal worst-case query count for returning a correct numerical repair on every input is exactly $2$.

This counts evaluations of the specified operations, not lines of code read or runtime. The requirement also changes if returning a program that invokes the unknown operations later is allowed instead of concrete numbers.

### Reusing known values

When at least one of $b$ or $c$ may change, the required number of additional queries is:

| Information already available | Decide whether repair is possible | Return one numerical repair |
| --- | ---: | ---: |
| Neither $x$ nor $y$ is known | 0 | 2 |
| $x$ is known | 0 | 1 |
| Both are known | 0 | 0 |

Only additional observations are counted: values already supplied elsewhere need not be queried again, whereas knowing the form of an equation does not supply its values.

If neither optional operation may change, feasibility depends on $x = y$, so when both values are unknown, both deciding feasibility and returning a numerical result (either a concrete repair or “impossible”) require $2$ queries in the worst case.

### Repair–observation duality

**Repair–observation duality** generalizes this to larger models by examining **which inputs remain consistent with the observations**:

- For a feasibility decision, all remaining inputs must be repairable, or all must be unrepairable.
- For a concrete repair, a single correction must work for every remaining input (or all remaining inputs must be unrepairable).

The theorems cover input families with shared structure and correction transport whose unknown values vary affinely. For finite-dimensional models over a finite field with linear known information and permitted observations, the repair equations determine which input differences must be distinguished and select a minimum observation set when sufficient observations exist. The resulting count is worst-case optimal even among adaptive deterministic procedures that choose each query from previous answers, and the results also detect when the permitted observations cannot determine the required answer.

## 6. Three takeaways from the model

1. **Fixing the change scope yields both repairs and impossibility evidence.** With optional operations disallowed, $y - x \neq 0$ certifies impossibility; permitting $b$ or $c$ removes the obstruction.
2. **Connections alone do not determine what must change; holonomy matters.** In the sign-reversing loop, $h$ cancels; without sign reversal, $h$ alone suffices.
3. **Deciding feasibility can require less information than producing a repair.** With one optional operation permitted in the original network, feasibility takes $0$ queries while a numerical repair takes $2$ additional queries ($1$ if one value is already known).

Ariadne and repair–observation duality tie all three together through the same repair equations.

## 7. Connections to dependency analysis and program repair

Studying change impact and multi-location repair builds on established software engineering work:

- **Program slicing (Weiser, 1984)** extracts statements affecting a variable at a chosen point via data and control dependencies—closely related to tracing checks that depend on the Japanese status string ([Program Slicing](https://faculty.cc.gatech.edu/~harrold/6340/cs6340_fall2009/Readings/Weiser.Slicing.TSE.pdf)).
- **Multi-line automated program repair (Angelix, 2016)** extracts repair constraints by symbolic execution and synthesizes patches across interdependent locations ([Angelix](https://discovery.ucl.ac.uk/id/eprint/10088929/)).
- **Must Fault Localization (Rothenberg & Grumberg, 2020)** characterizes sets of locations where every valid repair under a chosen repair scheme must modify at least one location ([Must Fault Localization for Program Repair](https://link.springer.com/chapter/10.1007/978-3-030-53291-8_33)).

The AAT construction starts from local representations, computes repairs and impossibility certificates across all permission scopes, maps corrections back to the original operations, and derives required observations from the same equations. Connecting dependency analysis, model correspondence, repair tools, and testing is a primary next research step.

## 8. Target workflow with ArchSig

Ariadne, repair–observation duality, and the small model above are proved in the research Lean formalization. Mapping real code to models satisfying the theorems' assumptions, translating corrections back into code edits, implementing the pipeline in ArchSig, and evaluating it in practice remain work ahead.

The target workflow combining an AI agent and ArchSig proceeds in five steps:

1. **State the requirements to preserve.** Give the AI agent the goal and constraints: add multilingual support and decouple internal state from display language while keeping return eligibility and legacy API responses unchanged.
2. **Trace status usage.** The agent traces order creation, return-button visibility, return API checks, and batch selection, recording every dependency on `"発送済み"` with source locations. These observed facts (Atoms) and constraints (Laws) are passed to ArchSig.
3. **Compare repairs across permission scopes.** ArchSig evaluates progressively broader scopes—from UI-only changes to internal state, business logic, and legacy API conversion—reporting obstructions for infeasible scopes and concrete repair candidates for feasible ones.
4. **Gather missing observations.** Where concrete repair requires additional facts (such as the full list of legacy API status values), ArchSig identifies what is missing and the agent inspects the relevant code or specifications, reusing what is already known.
5. **Apply and verify.** Following the chosen candidate, the agent moves internal checks to status IDs, translates display labels, converts at the legacy API boundary, and reruns the model check alongside tests for Japanese/English UI behavior and API compatibility. Runtime concerns such as races, I/O, and performance are verified with end-to-end and load tests.

By deriving both scope feasibility and required observations from one mathematical model, ArchSig aims to let developers refactor with checkable evidence of preserved requirements without rereading every line of code.

## References

- Mathematical definitions, relative boundary repair, and repair–observation duality in Lean: [AlgebraicArchitectureTheoryV2](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2) (MIT License)
