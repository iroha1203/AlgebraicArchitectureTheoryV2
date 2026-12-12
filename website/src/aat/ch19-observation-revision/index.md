---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 19: Observation Revision, Invalidation, and Multi-Source Integration"
heading: "Chapter 19: Observation Revision, Invalidation, and Multi-Source Integration"
eyebrow: "Part VI · Chapter 19"
abstract: "Formalizes appending versus revision spans of partial presentations, constructs semantic invalidation cones from structural constraint supports, separates operator factorizations from right-hand sides over PIDs, and characterizes minimal multi-source conflicts and minimal provenance supports."
description: "Chapter 19 of the SHIGURE monograph on Algebraic Architecture Theory: revision spans, semantic invalidation cones, invariant factor reuse for repairs, multi-source structural conflicts, and minimal provenance supports."
order: 124
llmsLabel: "AAT Ch. 19: Observation Revision and Multi-Source Integration"
sourcePath: "docs/aat/algebraic_geometric_theory/part_6/chapter_19_observation_revision_and_source_integration.md"
---

Appending observations narrows the candidate completions, whereas revising known values simultaneously removes previous candidates and introduces new ones. In this chapter, we distinguish these two operations and establish preservation conditions for definite evaluations. We trace the propagation of changes through structural constraints and compare the projections of completions outside that region directly from primitive data. Furthermore, we construct operator/right-hand-side separation for reusing repair equations, higher-order structural conflicts across multiple sources, and minimal item sets that sustain a conclusion after verification.

## 19.1 Information Addition and Revision Spans

**Definition 19.1 (Appending and Revision).**
For partial presentations as in Chapter 18, fix common carriers, signature, slot names, and value domains. Write $P_1\hookrightarrow P_2$ for an inclusion that deletes no records and only adds conditions. Then

**Equation (19.1)**

```math
\operatorname{Comp}(P_2)\subseteq\operatorname{Comp}(P_1).
```

A **revision**, which may delete records or replace values, is represented as a span $P_1\hookleftarrow P_0\hookrightarrow P_2$ via the commonly retained records $P_0$. This is distinguished from taking the union that simultaneously adopts both old and new records.

**Proposition 19.2 (Preservation of Definite Values under Nonempty Appending).**
If the completion fiber after appending is nonempty, then every formula truth value and output value that was definite before appending remains the same afterward. For conditional Laws as well, definite applicability and definite inapplicability are preserved, and when definitely applicable, definite truth values of the consequent are preserved.

**Proof.**
An evaluation taking the same value on all prior completions takes the same value on any nonempty subset of them. Applying this separately to the antecedent and the consequent yields the conditional claims. □

Mixed applicability and undecided formulas may become definite upon appending. When the completion fiber becomes empty, the presentation is inconsistent and this preservation proposition does not apply. In a revision span, an inclusion of the form Equation (19.1) need not hold between the two endpoints.

## 19.2 Invalidation Cones from Structural Constraints

**Setting 19.3 (Primitive Coordinates and Constraint Supports).**
Represent completions on the same carriers as elements of a product $X=\prod_{\lambda\in\Lambda}X_\lambda$ over the coordinate set $\Lambda$ of primitive items and slots. Specify each graph structural axiom of Chapter 18, typing and reference condition, shared-slot equality, and presentation record as a predicate $c$ with support $S_c\subseteq\Lambda$, such that satisfaction of $c$ depends only on the restriction to its support.

When single-valuedness of an operation is written in terms of graph membership, its support connects all output items for the same input. Totality connects all output candidates for that input, and the domain condition of a partial operation connects the domain item with its output candidates. A shared slot connects all of its occurrences. When a value selects a reference target, include in the support both the reference value and the corresponding items of all permitted targets; thus we retain not only the currently selected target, but all targets that could still be selected after revision. On infinite carriers, supports may be infinite sets.

Take the union of the constraints used at the two endpoints $P_1,P_2$, and let $\Delta$ be the set consisting of the supports of changed records and constraints together with all coordinates whose specified value within their value domain changed. Common structural constraints retain the same predicates. The **semantic invalidation cone** $C=\operatorname{Cone}(\Delta)$ is the smallest coordinate set containing $\Delta$ and satisfying

**Equation (19.2)**

```math
S_c\cap C\ne\varnothing\quad\Longrightarrow\quad S_c\subseteq C
```

for every constraint $c$. Since this condition is preserved under intersections, a smallest such set exists. It is a closure along the supports of the specified structural constraints, not a set requiring that the value of every included coordinate actually change.

**Theorem 19.4 (Invariance of Projections and Evaluations Outside the Cone).**
In Setting 19.3, assume that the completion fibers at both endpoints are nonempty. Then for every $W\subseteq\Lambda\setminus C$,

**Equation (19.3)**

```math
\operatorname{pr}_W\operatorname{Comp}(P_1)
=\operatorname{pr}_W\operatorname{Comp}(P_2).
```

Consequently, the possible values and definite values of any local evaluation computed solely from coordinates in $W$ are invariant. Likewise, for a local admissibility relation table over a fixed candidate set, if the primitive items determining that table lie in $W$, the set of possible tables is invariant.

**Proof.**
By Equation (19.2), the support of every constraint is either contained in $C$ or disjoint from $C$. Since the supports of all changed constraints were placed in $\Delta$, the constraints outside $C$ are identical at both endpoints. Any constraint with empty support is true at both endpoints under the nonemptiness hypothesis.

Let $B_i$ be the solution set of the inner constraints (on $C$) and $U$ the solution set of the common outer constraints (on $\Lambda\setminus C$). Splitting the coordinates gives $\operatorname{Comp}(P_i)=B_i\times U$. This does not assume a product decomposition of completions; it follows from the separation of supports of all primitive constraints. By nonemptiness at both endpoints, $B_1,B_2,U$ are nonempty, so the projection to the exterior is $U$ in both cases. Projecting further to $W$ yields Equation (19.3).

Because a local evaluation is the same function on this common projected image, its image is identical at both endpoints. Treating a local admissibility relation table as a single value listing the admissibility truth values of all candidate tuples, the same argument applies. □

For finitely many coordinates and constraints, iteratively adjoining any support that meets $\Delta$ terminates after at most $|\Lambda|$ strict enlargements. Nonemptiness is checked separately within the classes of Theorem 18.3. This allows re-evaluating inside the cone while preserving computations outside it.

**Example 19.5 (Dependency Invisible to Syntax Alone).**
Consider the fixed structural constraint $\xi=\eta$ and the old record $\xi=0$. The formula $\eta=0$ definitely holds. Replacing the record with $\xi=1$ turns it into definitely refuted. Although the only slot appearing syntactically in the formula is $\eta$, the constraint support $\{\xi,\eta\}$ couples them, so the cone contains both.

If a record on an independent slot $\zeta$ is retained in common, its projected image is unchanged. By contrast, if $\xi=1$ is appended while keeping $\xi=0$, the completion fiber becomes empty and the projection onto $\zeta$ also becomes empty; this case is treated as inconsistent, and the nonemptiness hypothesis of Theorem 19.4 cannot be omitted.

## 19.3 Repair Computation Separating Operator and Right-Hand Side

**Lemma 19.6 (Invariant Factor Form over a Principal Ideal Domain).**
For any finite matrix $M\in R^{m\times n}$ over a principal ideal domain $R$, there exist invertible matrices $U,V$ and nonzero elements $d_1\mid\cdots\mid d_r$ such that

**Equation (19.4)**

```math
UMV=D=\operatorname{diag}(d_1,\ldots,d_r,0,\ldots,0).
```

Gaussian elimination over a field and Lemma 21.24 over the integers provide effective constructions. When using an algorithm over a general $R$, we specify effective ring operations, equality and divisibility tests, quotient computation, and computation of Bézout coefficients.

**Proof.**
Move a nonzero entry to the top-left position. Because the ideal generated by two elements is principal, invertible two-row and two-column operations using Bézout coefficients replace the top-left entry by their generator. Once the top-left entry divides every entry in the first row and first column, subtract multiples to clear that row and column. If the remaining submatrix contains an entry not divisible by the top-left entry, add its row to the first row and repeat the Bézout step; the ideal generated by the top-left entry strictly enlarges.

In a principal ideal domain, every ascending chain of ideals stabilizes: its union is a principal ideal $(a)$, and the generator $a$ lies in some stage of the chain, from which point the chain equals the union. Hence this procedure terminates when the top-left entry divides all remaining entries. Inducting on the remaining submatrix yields the diagonal form, and because each stage's entry divides all subsequent entries, the divisibility chain holds. Every transformation is invertible, and their products yield $U$ and $V$. The zero matrix and empty rows or columns are covered by the same induction. □

**Theorem 19.7 (Recovering the Full Solution Fiber under Right-Hand-Side Revision).**
Over a principal ideal domain $R$, consider a repair system $Mp=b$ between finite free modules with fixed bases. Suppose the operator-side subpresentation $P_{\mathrm{op}}\subseteq P_0$ uniquely determines the matrix $M$, and the revision alters only the right-hand-side records $P_{\mathrm{rhs}}$ or provenance labels. Then the chosen invariant factor form of Equation (19.4), the homogeneous kernel, and the cokernel can all be preserved verbatim. For any concrete new right-hand side $b^{(2)}$, the full solution set is recovered by computing $u=Ub^{(2)}$ and checking

**Equation (19.5)**

```math
d_i\mid u_i\ (i\le r),\qquad u_i=0\ (i>r).
```

When these conditions hold, the full solution set is $p=Vy$ with $y_i=u_i/d_i$ ($i\le r$) and $y_j\in R$ ($j>r$). Moreover,

**Equation (19.6)**

```math
\ker_R M=\bigoplus_{j>r}RVe_j,\qquad
\operatorname{coker}M\simeq
\bigoplus_{i=1}^rR/(d_i)\oplus R^{m-r}.
```

**Proof.**
Because the primitive records and bases determining the operator remain in the common part, the same matrix $M$ is obtained before and after revision, and the already computed identity $UMV=D$ is unchanged. Setting $p=Vy$ transforms the equation into $Dy=u$, whose solvability is equivalent to the divisibility conditions on the nonzero diagonal entries and vanishing of the remaining rows. By integrality of $R$, each $y_i$ for nonzero $d_i$ is unique, while the remaining columns are free. Taking $b=0$ yields the description of the kernel, and quotienting by the diagonal image after invertible row operations yields the cokernel. A revision affecting only provenance labels leaves $b$ unchanged as well, so the full solution set itself is unchanged. □

For example, in $2p=b$, the cokernel $\mathbb Z/2\mathbb Z$ of the operator is fixed. Revising the right-hand side from $2$ to $4$ shifts the solution from $1$ to $2$, while revising it to $3$ makes the system unsolvable. Even though the reused kernel and cokernel remain fixed, the individual solution fiber changes.

When the right-hand side is itself undetermined, apply the same transformation to the $b$ given by each completion; for an affine family of right-hand sides, Proposition 18.9 and the integer observation conditions of Chapter 21 apply. When a revision alters items of the operator itself, or when the common part does not uniquely determine the operator, the hypotheses for reusing a single invariant factor form across all candidates are not satisfied.

## 19.4 Multi-Source Presentations and Higher-Order Structural Conflicts

**Definition 19.8 (Multi-Source Presentation over Shared Items).**
Over common carriers, signature, slot names, and fixed background conditions, take a finite family of finite presentations $(P_\alpha)_{\alpha\in\mathcal I}$ indexed by a finite set $\mathcal I$. The correspondence identifying items from different sources under the same names is included in the input. For $J\subseteq\mathcal I$, the union $P_J$ is the presentation imposing all records from the sources in $J$. Conflicting specifications for the same item are not overwritten; both are retained and tested for consistency.

**Theorem 19.9 (Finite Enumeration of Minimal Conflict Sets).**
Assume that nonemptiness of $\operatorname{Comp}(P_J)$ is decidable for every $J\subseteq\mathcal I$. Then all inclusion-minimal source sets $J$ with $\operatorname{Comp}(P_J)=\varnothing$ can be finitely enumerated. Pairwise consistency of every two sources does not guarantee joint consistency of all sources.

**Proof.**
Enumerate the finitely many subsets of $\mathcal I$ and retain those that are inconsistent while every single-element deletion is consistent. Since deleting records only enlarges the completion fiber, this is equivalent to consistency of all proper subsets. Decidability is provided by each of the finite representation classes in Theorem 18.3.

To show that pairwise checking is insufficient, take a total operation with one input and output value domain $\{0,1,2\}$. Let source $i$ record only the absence of output value $i$. Any two sources admit a completion assigning the remaining third value as output, whereas all three sources together forbid every output, contradicting totality. Hence the full three-source set is a minimal conflict set. □

By the same construction with output value domain $\{0,\ldots,n-1\}$, one obtains an example where conflict arises only when all $n$ sources are combined. This conflict arises from the graph structural axiom of a total operation, not from adding an evaluated Law to the completion conditions.

The same enumeration method applies to structural classes specifying injectivity or bijectivity: in that case, state injectivity or surjectivity explicitly as background conditions and include the corresponding input pairs or output candidates in the structural constraints. When injectivity itself is treated as a Law to be tested, do not move it into the background; instead evaluate it by supervaluation over the completion fiber.

## 19.5 Minimal Items Sustaining a Conclusion After Verification

**Setting 19.10 (Trusted Presentation and Unverified Candidates).**
Fix a trusted presentation $T$ and unverified candidate records $h_i$ indexed by a finite set $I$, and write $T_S=T\cup\{h_i\mid i\in S\}$. Assume first that $\operatorname{Comp}(T_I)\ne\varnothing$, so the candidates as a whole are structurally compatible. Being a candidate does not mean that the record has actually been verified.

Specify a formula $\varphi$ and a definite value $v\in\{\mathsf T,\mathsf F\}$. Let $\mathcal B_v$ be the set of completions of the trusted presentation whose truth value for $\varphi$ differs from $v$. For each $A\in\mathcal B_v$, define

**Equation (19.7)**

```math
E_A=\{i\in I\mid A\text{ does not satisfy candidate record }h_i\}.
```

**Theorem 19.11 (Minimal Provenance Support and Post-Verification Stability).**
In Setting 19.10, $\operatorname{Val}_{T_S}(\varphi)=v$ holds if and only if $S$ intersects every $E_A$ ($A\in\mathcal B_v$). Consequently, the inclusion-minimal sets of additional items are precisely the minimal transversals of this family of disagreement sets; we call them the **minimal provenance supports** of the conclusion.

Once every record in $S$ has been verified and adopted, regardless of which truth values are discovered for the remaining candidates and which of them are retracted, the conclusion remains $v$ as long as the trusted presentation and $S$ are retained and the completion fiber remains nonempty.

**Proof.**
Because the full set of candidates is consistent, $\operatorname{Comp}(T_S)$ is nonempty for every $S\subseteq I$. A completion $A\in\mathcal B_v$ is eliminated from $\operatorname{Comp}(T_S)$ if and only if $A$ fails to satisfy at least one candidate in $S$. Thus eliminating all bad completions is precisely the transversal condition. Because the condition is equivalent for every set $S$, inclusion-minimality also coincides.

Even if all information about the remaining candidates is discarded, every completion still lies in $\operatorname{Comp}(T_S)$. Adding confirmation or refutation of remaining candidates only restricts the completion fiber further, so whenever it remains nonempty, Proposition 19.2 preserves the definite value. This preservation is obtained without using any remaining candidate as a premise. □

If the assumption that all candidates are jointly consistent is dropped, check $\operatorname{Comp}(T_S)\ne\varnothing$ individually in addition to the transversal condition; an empty completion fiber is never accepted as a support. Conversely, if some bad completion satisfies every candidate, its set $E_A$ is empty, and verifying all candidates still does not suffice for the desired conclusion.

**Proposition 19.12 (Finite Decidability and Divergent Verification Outcomes).**
If nonemptiness of completions and definite evaluation of $\varphi$ are decidable for each $S\subseteq I$, then all minimal provenance supports can be computed finitely. If each item is assigned a nonnegative cost $c_i$ and finite sums $w(S)=\sum_{i\in S}c_i$ can be computed and compared, minimum-cost supports can also be computed. These decisions are executable for finite completion tables with decidable formulas, and for affine completions with affine systems of equations.

**Proof.**
For each of the finitely many subsets, test nonemptiness and the definite value, and discard any sufficient subset that properly contains another sufficient subset. When weights are given, compare costs among the surviving subsets; even when zero costs occur, removing unnecessary items from a minimum-cost set yields an inclusion-minimal minimum-cost solution. In finite tables we enumerate completions and evaluate formulas; in affine representations we apply Theorem 18.3 and Proposition 18.9. In every case the procedure terminates in finitely many steps. □

When verification yields an outcome differing from candidate $h_i$, do not adopt that candidate; record the actual result, rebuild the revision span, and recompute completion nonemptiness and supports. Theorem 19.11 is a statement about what holds *after* the designated candidates have been verified and adopted; it does not guarantee before verification that the desired outcome will be obtained.

**Example 19.13 (Two Minimal Supports).**
Fix integer subtraction and suppose a primitive quantity is coupled by $\omega=\xi-\eta$. Take unverified candidates $\xi=0$, $\eta=0$, and $\omega=0$, and take the conclusion to be $\xi=\eta$. All candidates are jointly consistent. Either verifying $\omega=0$ alone or verifying both $\xi=0$ and $\eta=0$ determines the conclusion. Because verifying only one of $\xi=0$ or $\eta=0$ leaves the other free to vary, there are two minimal supports: $\{\omega=0\}$ and $\{\xi=0,\eta=0\}$. Dropping the subtraction structural condition from the invalidation cone loses track of these two alternative dependencies.

## 19.6 Connection to Reconstruction from All Finite Tables

**Proposition 19.14 (Reaching a Complete Consistent Record).**
Suppose a family of partial presentations over fixed carriers covers every primitive item, assigns a unique value to each item, and agrees on all overlaps. If the full record satisfies the graph structural axioms and reference conditions, and furthermore all targeted mandatory Laws hold on all designated inputs, then its restrictions to finite item sets define an object of local tables in Construction 22.1. Hence it assembles into a unique structure by Theorem 22.2.

**Proof.**
Read the value of each primitive item from any presentation containing it; agreement on overlaps makes this independent of choices and yields restrictions to any finite set of items. Operation value items are uniquely recovered from domains and graphs, and conversely graphs are determined by domains and values. Forgetting the redundant operation value items while retaining quantity and constant value items therefore produces a table on the item set $\Lambda_X$ of Construction 22.1. Totality, single-valuedness, and domain compatibility of the graphs, together with satisfaction of Laws checked via term evaluation, match the three conditions of Construction 22.1. Hence the assembly of that chapter applies. □

Here satisfaction of Laws is confirmed from the completed record rather than mixed into the completion conditions of partial presentations. One does not omit the structural conditions of an infinitely merged full record on the basis of nonemptiness of each finite partial presentation alone. Recording all morphism graphs and their preservation conditions likewise recovers morphisms between objects by the same construction, and tables retaining fixed parts, admissible modifications, and evaluation conditions connect to Theorem 22.5.

Thus we progress from identification of primitive occurrences, through completions and definite evaluations of partial presentations, and their revision and integration, to a family of completed models. Chapter 20 studies sufficiency and public completions for obtaining outputs from such a family, and Chapter 21 investigates concrete repairs and observation costs.

[Previous Chapter: Partial Presentations, Missing Data, and Open Domains](../ch18-partial-presentations/) ·
[Table of Contents](../) ·
[Next Chapter: Observation Sufficiency and Selection](../ch20-observation-sufficiency/)
