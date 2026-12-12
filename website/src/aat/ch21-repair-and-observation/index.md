---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 21: Repair and Observation"
heading: "Chapter 21: Repair and Observation"
eyebrow: "Part VI · Chapter 21"
abstract: "Derives a linear correction equation from Ariadne's relative repair setup to separate the information needed for repairability judgment from that needed for concrete numerical correction, characterizing sufficiency, optimal adaptive query complexity, constructible stratification, a three-term conservation law, weighted and integer-coefficient observation, and joint scope-observation Pareto optimization."
description: "Chapter 21 of the AAT/SHIGURE Monograph: linear correction equations, dual obstructions, kernel conditions for judgment vs. numerical correction, optimal adaptive queries, constructible stratification, three-term conservation law, integer Smith normal form obstructions, overwrite replacements, and Pareto optimization."
order: 126
llmsLabel: "AAT Ch. 21: Repair and Observation"
sourcePath: "docs/aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md"
---

Enlarging the scope in which modifications are permitted also enlarges the range of defects that can be absorbed by corrections.
However, information sufficient to determine that a repair is possible does not necessarily determine uniquely which concrete correction values should be returned.
In this chapter, from the same actual inputs, fixed part, and admissible scope as Ariadne in Chapter 11, we construct a single linear correction equation and compare the information required to decide repairability with the information required to produce concrete numerical corrections.
We treat in order: the characterization by linear algebra over an arbitrary field, the optimal query count including adaptive procedures, and effective computation in finite coordinates together with recovery of actual repairs.
We further establish constructible stratification of sufficient sets with respect to structural parameters, changes in required information under scope enlargement, the gain of adaptive queries in nonlinear families, and a three-term conservation law for frozen scopes. When per-query costs are assigned, we determine the optimal cost via separating sets and adaptive tree recursion for finite candidates, and via weighted kernel conditions for affine families.
Over integer coefficients, we decompose observation conditions into free obstructions and congruence obstructions for each invariant factor. Finally, we compare translation corrections added to existing operations against overwrite replacements that specify concrete values for operations, and simultaneously optimize the admissible modification scope and the required observation cost.

## 21.1 Correction Equations from Actual Operations

First, in the relative repair setting of Chapter 11, we derive a linear correction equation from a family of inputs obtained by varying the reference actual operations with parameters, and verify that its groupoid of solutions coincides with the totality of actual repairs.

**Construction 21.1 (Actual Input Family and Linear Correction Problem).**
Fix a typed cellular presentation $K$, fixed part $P=K_{\mathrm{fix}}$, always-admissible edges $E_0$, candidate edges $\mathsf E$, and admissible scope $S\subseteq\mathsf E$ as in [Chapter 11](../ch11-ariadne-relative-repairs/).
Assume that the projection kernel of fiber automorphisms at each vertex (hereafter, the projection kernel) $A_v$ is a vector space over a field $k$, and that the kernel transport $\rho_e$ along each edge is a linear isomorphism.

We vary the reference actual operations by a parameter $v\in P_{\mathrm{in}}$, while keeping the projection kernels $A_v$, the kernel transports $\rho_e$, and the positions of fixed and forbidden edges common across all inputs.
We use an input family whose actual defect has the affine dependence

```math
\delta(v)=\delta_0+C_{\mathrm{in}}v
```

where $P_{\mathrm{in}}$ is a vector space over $k$, $C_{\mathrm{in}}$ is a linear map, and each $v\in P_{\mathrm{in}}$ gives an actual input satisfying the same primitive specification of Setting 11.1 (including the condition that $\delta(v)|_P=0$ on the fixed part).
In a general tower of categories, this affine dependence is assumed as an input hypothesis.
On the other hand, in the concrete affine network described below, we derive this affine form and all of its coefficients directly from the composition of primitive operations.

Set the correction space and the right-hand side to be

```math
P_S=C_S^1,\quad Y=C_{\mathrm{fix}}^2,\quad
D_S=d^1|_{P_S}:P_S\to Y,\quad
b_0=-\delta_0,\quad B_{\mathrm{in}}=-C_{\mathrm{in}}
```

Then the condition that a primitive repair satisfies all Laws is expressed by the linear equation

**Equation (21.1)**

```math
D_Sh=b_0+B_{\mathrm{in}}v,\qquad
\pi_S:Y\longrightarrow Y/\mathop{\mathrm{im}}\nolimits D_S
```

Here, the correction on any forbidden candidate edge $e\in\mathsf E\setminus S$ is $h_e=0$, while the space of all re-identifications is kept as $C_S^0=\{b\in C_{\mathrm{fix}}^0:d^0b\in P_S\}$.
We do not impose excessive conditions such as requiring $b$ to vanish individually at both endpoints of a forbidden edge.

**Generation in a Concrete Affine Network.**
Take a finite presentation $K$ and a vector space $A$; fix an invertible linear part $M_e$ for each edge, and specify the reference edges and face comparisons by

**Equation (21.2)**

```math
\widetilde L_e(v)(x)=M_ex+t_e^0+T_ev,\qquad
u_f(v)=\tau_{c_f^0+C_fv}
```

where $T_e,C_f$ are linear maps.
Since the translation component along a path $w$ is computed by the recursion $t_{we}(v)=M_et_w(v)+t_e(v)$, it is an affine expression in $v$.
Matching the linear parts of the two sides of each face, the defect of each face $f$ is obtained from actual composition as

```math
\delta_f(v)=c_f(v)+t_{\ell_f}(v)-t_{r_f}(v)
```

Each term of the differential $d^1$ is likewise constructed from products of $M_e$ along the same paths.

Furthermore, we impose on the parameter $v$ the condition that all Laws hold on the fixed part and the specified actual comparison equations of 3-cells.
The values on the fixed part themselves may vary with the input $v$, while a repair for each input $v$ preserves the values at that input as they are.
Choosing the constant part so that these conditions hold for all parameters and letting $P_{\mathrm{in}}$ be the common kernel of the linear parts, every point of $P_{\mathrm{in}}$ yields an actual input.
Moreover, for any nonempty fiber restricted by known information $Lv=s$, every point of the fiber is realized by this same formula.
We never restrict the candidates to a convenient finite subset of inputs to test the kernel condition.

For queries, we use values obtained by evaluating primitive operations at specified states and subtracting the known constant part.
For example, for any linear functional $\ell\in A^*$, evaluation at the origin $0$ yields

```math
\ell\bigl(\widetilde L_e(v)(0)-t_e^0\bigr)=\ell T_ev
```

Face comparisons and named parameters are read out in the same way, and we denote their permitted linear combinations by $\lambda_j(v)$.
Thus, the agreement between actual query results and the linear evaluations $\lambda_j(v)$ is proved by direct substitution into Equation (21.2).
When finite coordinates are specified, the linear part $M_ex$ can also be generated from its values on a basis.
In arbitrary dimension the same algebraic formulas remain well-defined, whereas the finite matrix algorithms described below are used only when finite coordinates are specified.

The linear equation (21.1) obtained in Construction 21.1 does not merely describe the existence of repairs; it recovers the entire groupoid of actual repairs, including re-identifications.

**Proposition 21.2 (Comparison Between the Equation and All Actual Repairs).**
Under Construction 21.1, for each input $v\in P_{\mathrm{in}}$, the action groupoid obtained by letting re-identifications $b\in C_S^0$ act on the solution set of Equation (21.1) via $b:h\to h+d^0b$ is equivalent as a category to the groupoid $\mathscr R_S(K;v)$ of all actual repairs for the same input $v$.
Moreover, this comparison preserves all inclusions of admissible scopes and all restrictions to closed subpresentations of declarations.

**Proof.**
First, consider the correspondence sending a solution $h\in P_S$ of Equation (21.1) to the family of actual edges $L_e^{v,h}=\iota(h_e)\widetilde L_e(v)$.
By substitution along actual paths (Lemma 11.3), the corrected defect is $\delta(v)+d^1h$, so all Laws hold if and only if Equation (21.1) holds.

Conversely, given the correction components $c_e$ of an actual repair, we extract $h_e$ by $\iota(h_e)=c_e\widetilde c_e(v)^{-1}$.
This $h_e$ is uniquely determined by membership in the projection kernel and the uniqueness of strong opcartesian factorizations.
Moreover, the actual equalities on fixed and forbidden edges translate directly back to $h_e=0$.

Next, we compare morphisms (re-identifications).
By kernel transport in Equation (11.1), the actual re-identification condition $L'_e=b_tL_eb_s^{-1}$ is equivalent to $h'=h+d^0b$, and the converse follows from the same equation.
Since identities and composition correspond respectively to the zero element and addition in the projection kernels, this comparison recovers all objects, all morphisms (all $\mathrm{Hom}$ sets), and composition.
Finally, restriction to a closed subpresentation and inclusion of admissible scopes both act as the same restriction and inclusion on the components $h,b$, and therefore commute with all comparison formulas. $\square$

Sending this construction into [Proposition 11.5a](../ch11-ariadne-relative-repairs/) yields a constrained change family of Chapter 8 with empty active domain, fixed external group, admissibility rule $H_S$, and trivial evaluation condition $V=E=\mathbf 1$.
Concretely, evaluating the equivariant map on an edge at the origin extracts $h_e$, and conversely $x\mapsto\rho_ex+h_e$ recovers the map, giving the comparison.
Even for presentations with general fixed identifications, we retain the record $t$ and recover $h=h^B-d^0t$ and $b=\gamma-t'+t$, so no re-identifications are lost.

## 21.2 Residual Obstruction and Dual Observation

In the linear-algebraic theorems from this section onward, we treat vector spaces of arbitrary dimension over an arbitrary field $k$, arbitrary linear maps $D_S:P_S\to Y$ and $B_{\mathrm{in}}:P_{\mathrm{in}}\to Y$, and a constant vector $b_0\in Y$.
Construction 21.1 is a concrete instance applying this general framework to actual repair problems.

First, we summarize the solvability of Equation (21.1), the behavior of the residual obstruction along input directions, and dual certificates of insolvability.

**Theorem 21.3 (Solvability, Input Directions, and Insolvability Certificates).**
Set the right-hand side to $r(v)=b_0+B_{\mathrm{in}}v$, the residual obstruction to $o_S(v)=\pi_Sr(v)$, and the obstruction map in input directions to $A_S=\pi_SB_{\mathrm{in}}$.
Then Equation (21.1) is solvable if and only if $o_S(v)=0$.
Furthermore, choosing one solvable input $v_*$, for every input displacement $n\in P_{\mathrm{in}}$ we have

**Equation (21.3)**

```math
o_S(v_*+n)=A_Sn,\qquad
P_{\mathrm{in}}/\ker A_S\xrightarrow{\sim}\mathop{\mathrm{im}}\nolimits A_S,\quad
[n]\longmapsto A_Sn
```

Moreover, Equation (21.1) is insolvable if and only if there exists a dual element $\psi\in Y^*$ satisfying $\psi D_S=0$ and $\psi(r(v))\ne0$.

**Proof.**
By the definition of the quotient map $\pi_S:Y\to Y/\mathop{\mathrm{im}}\nolimits D_S$, the condition $\pi_Sr(v)=0$ is equivalent to $r(v)\in\mathop{\mathrm{im}}\nolimits D_S$, which is precisely the solvability of Equation (21.1).
At a solvable reference point $v_*$, we have $o_S(v_*)=0$, so linearity gives $o_S(v_*+n)=o_S(v_*)+A_Sn=A_Sn$.
The induced map from the quotient space $P_{\mathrm{in}}/\ker A_S$ to the image $\mathop{\mathrm{im}}\nolimits A_S$ is injective because we quotient by the kernel, and surjective by the definition of the image.

We prove the equivalence for insolvability certificates.
If Equation (21.1) is insolvable, then the class $[r(v)]$ is a nonzero element of the quotient space $Y/\mathop{\mathrm{im}}\nolimits D_S$.
Choose a basis of the quotient space containing this nonzero element, construct the linear functional taking value $1$ on $[r(v)]$ and $0$ on all other basis elements, and compose with $\pi_S$; this produces $\psi\in Y^*$ with $\psi D_S=0$ and $\psi(r(v))=1\ne0$.
Conversely, if such a $\psi\in Y^*$ exists and Equation (21.1) had a solution $h$, then $\psi(r(v))=\psi(D_Sh)=0$, a contradiction. $\square$

This existence theorem for dual certificates does not require finite dimensionality; it is a purely algebraic existence proof involving a choice of basis.
On the other hand, when finite coordinates and effective field operations are given, an insolvability certificate can be computed concretely by Gaussian elimination finding rows of the left kernel (the solution space of $\psi D_S=0$).
Let us note the difference in roles compared with Chapter 11: whereas the choice of admissible scope in Chapter 11 varied the map $D_S$ itself, the choice of observations in this chapter fixes that same $D_S$ and asks how well input directions $n$ can be distinguished.

In the finite-dimensional case, a direct correspondence with the dual evaluations of Chapters 16 and 20 is also visible.
Placing the two-term complex $P_S\xrightarrow{D_S}Y$ in degrees $0,1$, its first cohomology $H^1$ is the cokernel $Y/\mathop{\mathrm{im}}\nolimits D_S$.
The dual cycles of Theorem 16.15 coincide with $\psi\in Y^*$ satisfying $\psi D_S=0$, and the period of the designated class $o_S(v)$ is $\langle o_S(v),[\psi]\rangle=\psi b_0+\psi B_{\mathrm{in}}v$.
Hence, if the permitted queries include the linear evaluation $\lambda_\psi=\psi B_{\mathrm{in}}$, adding the known constant $\psi b_0$ yields the period observation of Chapter 20.
If we read out a collection of $\psi$ spanning the dual of the cokernel, their values completely determine $o_S(v)$, and solvability is equivalent to all these values vanishing.
The condition that all periods vanish on the difference $n$ of two inputs is $B_{\mathrm{in}}n\in\mathop{\mathrm{im}}\nolimits D_S$, i.e., $A_Sn=0$.
This matches the kernel condition for repairability judgment established in the next section, and is sharply distinguished from the kernel condition $B_{\mathrm{in}}n=0$ for numerical correction.

## 21.3 Sufficiency Conditioned on Known Information

Under a situation where linear known information is given in advance, we characterize the condition for a set $J$ of additional linear queries to be sufficient for judgment, and the condition for it to be sufficient for returning concrete numerical corrections, each as a kernel inclusion.

Fix linear known information $L:P_{\mathrm{in}}\to I_{\mathrm{known}}$ and its observed value $s\in I_{\mathrm{known}}$, and let $F_s=L^{-1}(s)$ be the nonempty fiber and $N=\ker L$ its kernel.
Let $J_0$ be the index set of permitted queries, let $\lambda_j:P_{\mathrm{in}}\to k$ be the exact linear evaluation for each $j\in J_0$, and for any subset $J\subseteq J_0$, write the observation map as $O_Jv=(\lambda_j(v))_{j\in J}$.

The output for numerical correction is either a single correction vector $h\in P_S$ with all components evaluated as concrete values, or the symbol $\bot$ denoting insolvability.
Define the validity of an output for an input $v\in F_s$ by

**Equation (21.4)**

```math
\mathop{\mathrm{Valid}}\nolimits(v,h)\iff D_Sh=r(v),\qquad
\mathop{\mathrm{Valid}}\nolimits(v,\bot)\iff r(v)\notin\mathop{\mathrm{im}}\nolimits D_S
```

Here, $O_J$ is said to be *sufficient for judgment* if the truth value of solvability factors through a function on the observation image $O_J(F_s)$, and *sufficient for numerical correction* if there exists a function on the same observation image $O_J(F_s)$ that returns an output satisfying Equation (21.4) for every input $v\in F_s$.
Note that this definition of numerical output does not allow leaving free variables in the output to be evaluated later on the unknown input.

**Theorem 21.4 (Two Kernel Conditions for Judgment and Numerical Correction).**
Assume that the nonempty fiber $F_s$ contains at least one solvable input $v_*$.
Then, for every subset $J\subseteq J_0$, the following two equivalences hold:

**Equation (21.5)**

```math
\begin{aligned}
O_J\text{ is sufficient for judgment}
&\iff N\cap\ker O_J\subseteq\ker(\pi_SB_{\mathrm{in}}),\\
O_J\text{ is sufficient for numerical correction}
&\iff N\cap\ker O_J\subseteq\ker B_{\mathrm{in}}.
\end{aligned}
```

**Proof.**
First, we prove necessity for judgment sufficiency.
Take $n\in N\cap\ker O_J$; then $v_*+n\in F_s$ and $O_J(v_*+n)=O_J(v_*)$, so $v_*+n$ has the same observation value as $v_*$.
By judgment sufficiency and the solvability of $v_*$, the input $v_*+n$ must also be solvable, whence Equation (21.3) yields $\pi_SB_{\mathrm{in}}n=o_S(v_*+n)=0$.
Conversely, assume $N\cap\ker O_J\subseteq\ker(\pi_SB_{\mathrm{in}})$.
If two inputs $v,w\in F_s$ have equal observation values, then $v-w\in N\cap\ker O_J$, so by the assumed inclusion $o_S(v)-o_S(w)=\pi_SB_{\mathrm{in}}(v-w)=0$, i.e., $o_S(v)=o_S(w)$.
Therefore the truth value of solvability is constant on each observation fiber, and judgment sufficiency follows by Theorem 20.4.

Next, we prove necessity for numerical correction sufficiency.
If $O_J$ is sufficient for numerical correction, then the same output is returned for $v_*$ and $v_*+n$ ($n\in N\cap\ker O_J$), since they have the same observation value.
Because $v_*$ is solvable, that common output is a single correction vector $h\in P_S$, and Equation (21.4) gives $D_Sh=r(v_*)=r(v_*+n)$.
Taking the difference of both sides yields $B_{\mathrm{in}}n=0$.
Conversely, assume $N\cap\ker O_J\subseteq\ker B_{\mathrm{in}}$; then all inputs $v$ belonging to the same observation fiber have a common right-hand side $r(v)$.
If this common right-hand side does not lie in $\mathop{\mathrm{im}}\nolimits D_S$, return $\bot$; if it lies in the image, choose one preimage $h\in P_S$ and return it. That same $h$ satisfies Equation (21.4) at every point of the observation fiber.
(Note that by constructing once in advance a linear section onto $\mathop{\mathrm{im}}\nolimits D_S$ via a choice of basis, this choice of preimage can be made uniformly across all observation fibers.) $\square$

In Theorem 21.4, the existence of a solvable reference point $v_*$ is used essentially in both necessity proofs.
Indeed, if every input in $F_s$ is insolvable, then for both judgment and numerical correction the constant output "insolvable" ($\bot$ for numerical output) suffices, requiring $0$ additional queries.
In that case, the inclusions in Equation (21.5) are not imposed as necessary conditions.
Likewise, for the empty fiber $F_s=\varnothing$, a $0$-query procedure can be specified, though that is not a case of returning a decision on realizable inputs.

When the observation set $J$ is finite, the kernel conditions of Theorem 21.4 can be rewritten as inclusions in the dual space (or of row spaces in finite dimensions).

**Corollary 21.5 (Dual Representation for Finite Observations).**
When $J\subseteq J_0$ is a finite set, for any linear map $C:P_{\mathrm{in}}\to W$ we have

**Equation (21.6)**

```math
N\cap\ker O_J\subseteq\ker C
\iff
\{\phi C|_N:\phi\in W^*\}
 \subseteq\mathop{\mathrm{span}}\nolimits\{\lambda_j|_N:j\in J\}
```

In a finite-dimensional coordinate representation, this is equivalent to the row-space inclusion $\mathop{\mathrm{row}}\nolimits(C)\subseteq\mathop{\mathrm{row}}\nolimits(L)+\mathop{\mathrm{span}}\nolimits\{\lambda_j:j\in J\}$.
In particular, under the hypothesis of Theorem 21.4 (the existence of a solvable reference point $v_*$ in the nonempty fiber $F_s$), substituting $C=\pi_SB_{\mathrm{in}}$ and $C=B_{\mathrm{in}}$ yields necessary and sufficient (equivalent) conditions for judgment and numerical correction, respectively.

**Proof.**
We prove left-to-right.
When $N\cap\ker O_J=\ker(O_J|_N)$ is contained in $\ker(C|_N)$, for every $\phi\in W^*$ the linear functional $\phi C|_N$ vanishes on $\ker(O_J|_N)$, and hence factors through a linear functional on the image $\mathop{\mathrm{im}}\nolimits(O_J|_N)\subseteq k^J$.
Extending this functional to the entire finite-dimensional space $k^J$ expresses it as a finite linear combination of coordinate functionals, giving $\phi C|_N\in\mathop{\mathrm{span}}\nolimits\{\lambda_j|_N:j\in J\}$.

Conversely, assume the right-hand side.
Since any linear combination of $\lambda_j|_N$ vanishes on the common kernel $N\cap\ker O_J$, we have $\phi(C(n))=0$ for every $n\in N\cap\ker O_J$ and every $\phi\in W^*$.
Because any nonzero vector $C(n)\ne0$ can be detected by some dual element $\phi\in W^*$, vanishing for all $\phi\in W^*$ is equivalent to $C(n)=0$, whence $N\cap\ker O_J\subseteq\ker C$.
In finite-dimensional spaces, $(\ker L)^\perp=\mathop{\mathrm{row}}\nolimits(L)$ for the orthogonal complement, yielding the row-space inclusion. $\square$

Note that for an infinite set $J$, the kernel inclusion condition itself still holds in the form of Theorem 21.4, whereas the proof of the dual representation using the span of finite linear combinations as in Equation (21.6) applies to finite observation sets.

## 21.4 Judgment, Numerical Correction, and Repair Expressions

The kernel conditions of Theorem 21.4 concerned static observation sets $J$, but in practice one may also consider adaptive procedures that choose the next query based on previous answers.
In this section, we determine the optimal worst-case number of additional queries including adaptive deterministic procedures, and illustrate the differences among judgment, numerical correction, and operation-referencing expressions on concrete examples.

**Theorem 21.6 (Optimal Additional Query Count by Output Type).**
Take the linear data and nonempty fiber $F_s$ of Section 21.3, with all points of $F_s$ as unknown inputs.
The permitted queries are obtaining the exact value $\lambda_j(v)$ for each $j\in J_0$.
Consider deterministic procedures that, from the finite sequence of answers received so far, return either the next query or a final output, and that halt in finitely many steps with a valid answer on every input $v\in F_s$ (internal computation is not counted).

Then, if $F_s$ contains a solvable input, the optimal worst-case number of additional queries for judgment and for numerical correction, respectively, is given by

**Equation (21.7)**

```math
m_C=\min\{|J|:J\subseteq J_0\text{ is finite},\
              N\cap\ker O_J\subseteq\ker C\},
\quad C=\pi_SB_{\mathrm{in}},\ B_{\mathrm{in}}
```

If the set of candidate finite subsets is empty, we set $m_C=\infty$, in which case no deterministic procedure exists that halts and answers correctly on all inputs for the corresponding output.
On the other hand, if every input in $F_s$ is insolvable, Equation (21.7) does not apply, and the optimal query count for both outputs is $0$.

**Proof.**
First, suppose $F_s$ contains a solvable input; fix one such input $v_*$.
To prove the lower bound, take any deterministic procedure that halts and answers correctly on all inputs, and let $J$ be the set of indices queried during its finite execution on input $v_*$.
For any $n\in N\cap\ker O_J$, the input $v_*+n\in F_s$ returns the same value as $v_*$ on every query in $J$.
Hence, by induction using the determinism of the procedure, the execution on $v_*+n$ reproduces the exact same sequence of queries and the exact same final output as on $v_*$.
For judgment output, both inputs being solvable implies $\pi_SB_{\mathrm{in}}n=0$; for numerical output, the same correction vector $h$ satisfying both right-hand sides implies $B_{\mathrm{in}}n=0$.
Therefore $J$ is a finite sufficient set for the corresponding $C$, and since its cardinality $|J|$ is at most the length of the execution on $v_*$, the worst-case query count of any procedure is at least $m_C$.
If no finite sufficient set exists, finite termination on $v_*$ itself leads to a contradiction.

Next, we prove the upper bound.
If a finite sufficient set exists, choose a finite set $J$ of minimum cardinality and form the procedure that queries all elements of $J$ in a fixed order.
By Theorem 21.4, each observation fiber admits a common valid output, so returning that output is correct on all inputs and uses at most $|J|=m_C$ queries in the worst case.
Combined with the lower bound, the optimal value equals $m_C$.

Finally, if every input in $F_s$ is insolvable, the procedure that performs no queries and returns the constant output "insolvable" (or $\bot$) is correct on all inputs, so the optimal query count is $0$. $\square$

Over a general field, Theorem 21.6 gives the optimal value for set-theoretic procedures that select an output from the history of answers.
When finite encodings of field elements, equality testing, and solving linear equations are effective, the construction of actually computable procedures is treated in the next section.

**Example 21.7 (Computing Both Information Quantities on the Same Finite Affine Network).**
Use the network over the finite field $\mathbb F_3$ introduced in Example 11.14, with unknown input $v=(x,y)$.
The fixed loops are $r_x(t)=t+x,\ r_y(t)=t+y$, the always-admissible edges are $e,a$, and the candidate edges are $b,c$.
Restating the correction equation,

**Equation (21.8)**

```math
D(u,h,z,w)=(u+z,\ u-z+w),\qquad r(v)=(x,y)
```

The queries $x=r_x(0)$ and $y=r_y(0)$ are exact evaluations of primitive operations.
If we add the difference $d=y-x$ to the set of permitted queries, we explicitly declare that linear combination as a single independent query (this is a different specification assigning unit cost per query, not an implicit recounting of two evaluations as one).

First, consider the case where both candidate edges are forbidden ($S=\varnothing$).
Then $D_\varnothing(u,h)=(u,u)$, the quotient map is $\pi_\varnothing(r_1,r_2)=r_2-r_1$, and the input map is $B_{\mathrm{in}}=1_{k^2}$.
With no known information, for the query set $\{x,y,d\}$ the optimal value is $1$ for judgment and $2$ for numerical correction.
The former holds because judgment depends only on whether $d=0$, whereas for the latter, even along the solvable line $x=y$, the correction value $u=x$ varies with the input.
In Equation (21.5) as well, $\ker d$ is contained in $\ker(\pi_\varnothing B_{\mathrm{in}})$ but not in $\ker B_{\mathrm{in}}=0$.
Indeed, any single query has a nonzero kernel, and only two independent queries determine all inputs.

Next, enlarge the admissible scope to $S=\{c\}$; then $D_S(u,h,w)=(u,u+w)$ becomes surjective, so every input is repairable.
The optimal value for judgment drops to $0$, while the optimal value for numerical correction remains $2$, returning for example $(u,h,z,w)=(x,0,0,y-x)$.
Adding the known information $x=s$ narrows the kernel to $N=\{(0,y)\}$, and the optimal value for numerical correction drops to $1$.
This is a computation that narrows only the kernel of known information without changing the query set on unknown inputs.

A similar distinction arises locally on each face.
The local equation $u+z=x$ for the first face alone is solvable for all inputs, yet returning a concrete numerical pair $(u,z)$ requires the value of $x$.
For the second face alone as well, the truth value of repairability and the numerical values of a local repair are distinct outputs.
Globally, both sides of Equation (21.8) must be satisfied simultaneously while retaining the shared variables $u,z$ and the free variable $h$.

**Example 21.8 (Numerical Correction and Operation-Referencing Expressions for a Ledger).**
In the same split ledger as in Chapters 8 and 20, we seek a repair of the `compact` operation preserving the readout $p(B,C)=B+C$.
Fix the base, external inputs, and readout $p$, and let the candidate operation under observation be $c_v(B,C)=(B+v,C)$.
Suppose the permitted correction is adding a constant $h$ to the second coordinate; then

```math
c_v^h(B,C)=(B+v,C+h),\qquad p c_v^h-p=v+h
```

Hence $D(h)=h$, $b_0=0$, and $B_{\mathrm{in}}(v)=-v$, so the obstruction to repairability is always zero.
Since every input is solvable, judgment requires no queries at all.
On the other hand, the evaluated numerical correction is $h=-v$, for which a single evaluation reading the first coordinate of $c_v(0,0)$ is necessary and sufficient.

By contrast, an operation-referencing expression such as "add the negation of the first coordinate of $c_v(0,0)$" can be written down even before performing any query.
However, that is a different kind of output—returning an expression to be evaluated later on the unknown operation—and differs from the evaluated numerical correction defined in Equation (21.4).
Of course, once the evaluation of the primitive operation is completed, both yield the same actual repair.

## 21.5 Recovery of Actual Repairs from Optimal Observations

We now translate the linear-algebraic characterizations developed so far into a concrete algorithm under finite coordinates and effective field operations, completing the procedure that recovers actual repairs of Chapter 11 from the resulting numerical corrections.

**Proposition 21.9 (Solving in Finite Coordinates and Recovery of Actual Repairs).**
Assume that the vector spaces $P_{\mathrm{in}},P_S,Y,I_{\mathrm{known}}$ are all finite-dimensional and that the index set $J_0$ of permitted queries is finite.
Assume further that elements of the field $k$ have finite representations and that the four arithmetic operations and zero testing halt in finite time and return exact values.

Then, given the matrices $D_S,B_{\mathrm{in}},L$, the vectors $b_0,s$, and the row vector of each query as input, all of the following can be executed by finite computation:

1. Deciding the nonemptiness of the known-information fiber $F_s$, the existence of a solvable reference point, and the existence of a sufficient query set for each output (judgment and numerical correction).
2. For each output admitting a sufficient set, generating a minimum sufficient set and a correct procedure.
3. For each output admitting no sufficient set, generating certificate data witnessing the nonexistence of any correct procedure.

Moreover, if the evaluation of actual operations and the action of the projection kernels in Construction 21.1 are also effective, then the corresponding actual repair can be recovered directly from the obtained numerical correction.

**Construction and Proof.**
The procedure consists of four stages.

First, we test the nonemptiness of the known-information fiber and the existence of a solvable reference point.
We test the solvability of the linear equation $Lv=s$ by Gaussian elimination; if it has no solution, we report "no realizable input" and return a $0$-query procedure for both outputs (its correctness condition holds vacuously on the empty input set).
If $Lv=s$ is solvable, we next solve the simultaneous system $Lv=s,\ D_Sh-B_{\mathrm{in}}v=b_0$.
If this system is insolvable, then the nonempty fiber $F_s$ is insolvable at every point, so we return a $0$-query constant-output procedure for both outputs.
If it is solvable, we take the $v$-component of a particular solution as a solvable reference point $v_*$, and at the same time compute a basis of the kernel $N=\ker L$ by Gaussian elimination.

Second, we generate either a minimum sufficient set or certificate data for nonexistence.
Having constructed matrices for the image and cokernel of $D_S$ via Gaussian elimination, we enumerate all subsets $J\subseteq J_0$ in nondecreasing order of cardinality and test the inclusion condition of Equation (21.5) or Equation (21.6) for each $J$ by finite-matrix Gaussian elimination.
The first set satisfying the condition is a minimum sufficient set.
If all candidates fail, no finite sufficient set exists.
In that case, in particular, the kernel inclusion fails for the full set $J_0$, so by Gaussian elimination we can concretely choose a vector $n$ satisfying $n\in N\cap\ker O_{J_0}$ and $C(n)\ne0$ (where $C$ is $\pi_SB_{\mathrm{in}}$ or $B_{\mathrm{in}}$ according to the target output).
Then the inputs $v_*$ and $v_*+n$ return the same answers on all permitted queries, yet differ in repairability for judgment output and admit no common numerical correction for numerical output.
Hence this pair $(v_*,n)$ serves as certificate data witnessing the nonexistence of a correct procedure. (For example, when $D_S=B_{\mathrm{in}}=1_k$, $b_0=0$, with no known information and no queries, repairability is always true, yet no single correction $h=v$ can be returned uniformly for all inputs.)

Third, we execute the procedure using the chosen minimum sufficient set $J$.
Let $y$ be the answer vector obtained from the actual queries, and solve the simultaneous system $Lv=s,\ O_Jv=y$ to obtain a representative input $v_y$ (if the answers come from an actual input, this system is necessarily solvable).
For judgment output, test whether $\pi_Sr(v_y)=0$ and return the truth value.
For numerical output, solve the equation $D_Sh=r(v_y)$, returning a particular solution $h$ if solvable and $\bot$ if insolvable.
By the kernel condition (21.5), changing the choice of representative $v_y$ does not change the truth value for judgment, and for numerical output the right-hand side $r(v_y)$ itself coincides, so the returned correction $h$ is valid for the unknown actual input as well.

Fourth, we verify termination and recovery of actual repairs.
Gaussian elimination necessarily terminates because it determines pivots one by one across finitely many rows and columns, and invertible elementary row operations together with substitution of free variables establish a bidirectional correspondence with all solutions.
Moreover, whenever an inconsistent row $0=c\ne0$ appears, recording the linear combination of original rows recovers a dual insolvability certificate $\psi$.
Finally, applying the obtained numerical correction $h$ to the primitive edges as $L_e^{v,h}=\iota(h_e)\widetilde L_e(v)$ yields, by Proposition 21.2, an actual repair satisfying the same Laws, fixed part, and forbidden edges.
Note that if one wishes to output the recovered actual edges as full coordinate tables, the coordinates of the reference actual edges must also be obtained from input or additional evaluations.
We distinguish the stage of acting on primitive operations by correction values from the stage of writing out full tables of the resulting actual edges. $\square$

When the base field $k$ is finite, one can also directly enumerate all inputs and all corrections from the field's operation tables and finite coordinates.
First, for each input $v$ in the fiber $F_s$, enumerate all of $P_S\cup\{\bot\}$ to find the set of valid outputs satisfying Equation (21.4).
Next, test the finitely many subsets $J\subseteq J_0$ in nondecreasing order of cardinality, partitioning all inputs into observation fibers according to their answer tuples.
For judgment output, check whether solvability is constant on each fiber; for numerical output, check whether the intersection of the valid output sets over all inputs in each fiber is nonempty.
For the first set $J$ passing the check, define the procedure that returns that judgment value or one element of the common output intersection for each answer tuple; by definition this procedure is correct, and conversely, if a correct output function exists, each intersection is nonempty so the check necessarily succeeds.
When a solvable input exists, by Theorems 21.4 and 21.6, the minimum found by this enumeration method also agrees with the optimal value including adaptive procedures (empty inputs and all-insolvable inputs are handled in advance with $0$ queries).
Since the field, the number of coordinates, and the query set are all finite, all iterations over inputs, outputs, and subsets necessarily terminate.

Guided by these results for linear repairs, we formulate the problem of necessary information for general families of solutions as follows.

**Problem 21.10 (Necessary Information for General Families of Solutions).**
For a family of solutions $p:\mathcal F\to\mathcal U$ defined in Construction 20.5 of Chapter 20, specify known information $\eta$ and permitted queries.
Construct a comparison preserving all candidates, evaluations, and output relations within the same observation fiber, and characterize sufficiency and optimal query complexity for each of the following outputs: concrete solutions in a nonlinear family, isomorphism classes of solutions, the groupoid of all solutions, local sections in a specified topology, and global regular sections.
Just as Equation (21.5) was derived for linear numerical output, derive conditions for fiberwise common outputs from primitive admissibility rules.
Sections 21.6–21.8 below treat pointwise judgment and numerical correction in regular linear matrix families, and finite nonlinear judgment families.
Within this problem, outputs consisting of general nonlinear solutions, isomorphism classes, and groupoids, as well as sufficiency for local and global regular sections, remain to be characterized separately.

## 21.6 Structural Parameters and Stratification of Necessary Information

We separate unknown inputs from known structural parameters.
At each point where the structure is fixed, Theorems 21.4–21.6 apply, but the sufficient sets and optimal values vary with the structure.
This variation can be described by vanishing and nonvanishing conditions on finitely many minors.

**Setting 21.11 (Regular Matrix Family Generated from Primitive Operations).**
Let $T=\mathop{\mathrm{Spec}}\nolimits A$ be an affine scheme of finite type over a field $k$, and fix a finite cellular presentation, fixed part, always-admissible edges, and candidate edge set $\mathsf E$.
Assign coordinates of finite free $A$-modules to each projection kernel, and give the linear parts $M_e$ and their inverses, together with the constant parts and input coefficients of translations in Equation (21.2), by matrices over $A$.
Agreement of linear parts on faces and comparison equations of 3-cells are imposed as equations of this primitive family.
The unknown input $v$ has coordinates in a fixed $A^n$. Known information and input conditions are given by finitely many linear evaluations; combining them with the Laws on the fixed part gives a finite linear system written $Lv=s$, so $L$ is an $m\times n$ matrix for some finite $m$.
Fix a finite named query set $J_0$, where each query is a linear value obtained from evaluating primitive operations and subtracting the constant part.

At each point $t\in |T|$, treating the structural parameter $t$ as known, we consider over the residue field $K_t=\kappa(t)$ the system

**Equation (21.9)**

```math
D_{S,t}h=b_{0,t}+B_tv,\qquad L_tv=s_t,\qquad
O_{J,t}v=(\lambda_{j,t}(v))_{j\in J},
\quad S\subseteq\mathsf E,\ J\subseteq J_0
```

Here $D_S$ is the matrix formed by taking the columns of the same $d^1$ belonging to the admissible coordinates, and $B$ denotes $B_{\mathrm{in}}$ in this section.
All matrices and right-hand sides are generated from primitive data.
Indeed, products of $M_e$ along paths and the translation recursion produce $\delta_0,C_{\mathrm{in}},d^1$, yielding $b_0=-\delta_0$ and $B=-C_{\mathrm{in}}$.
The constant and linear parts of the input equations imposed on the fixed part and 3-cells give the corresponding rows of $L,s$, and evaluations at specified states give the rows of $O_J$.
Since these involve only finitely many additions and multiplications, they are regular over $A$ and commute with arbitrary base change.
After imposing the input equations simultaneously, every solution of $L_tv=s_t$ is an actual input of Construction 21.1.

**Theorem 21.12 (Constructible Partition for Sufficient Sets and Optimal Query Counts).**
Under Setting 21.11, $|T|$ can be partitioned into finitely many constructible subsets on each of which, for all $S$ and $J$, the following data are constant:

1. Whether the known-information fiber $F_t=\{v:L_tv=s_t\}$ is empty, nonempty with all inputs insolvable, or contains a solvable input.
2. Whether $J$ is sufficient for judgment, and whether $J$ is sufficient for numerical correction.
3. The optimal worst-case query counts $m_{\mathrm{dec}}(S,t),m_{\mathrm{num}}(S,t)\in\{0,\ldots,|J_0|\}\cup\{\infty\}$ for both outputs.

When the input fiber is empty, sufficiency holds vacuously as a condition on the empty set and the optimal value is $0$, while the first datum distinguishes this case from the all-insolvable case.
The value $\infty$ represents the case where a solvable input exists and even using all queries is not sufficient.

**Proof.**
Form all of the following matrices over $A$, with blocks stacked vertically or horizontally in the displayed order:

**Equation (21.10)**

```math
Q_J=\binom{L}{O_J},\qquad
M_S=\begin{pmatrix}L&0\\-B&D_S\end{pmatrix},\qquad
c=\binom{s}{b_0},\qquad
K_{S,J}=\begin{pmatrix}D_S&B\\0&Q_J\end{pmatrix}.
```

First, $F_t\ne\varnothing$ is equivalent to $\mathop{\mathrm{rank}}\nolimits L_t=\mathop{\mathrm{rank}}\nolimits [L_t\ s_t]$.
The condition that a solvable input and its correction exist simultaneously is $\mathop{\mathrm{rank}}\nolimits M_{S,t}=\mathop{\mathrm{rank}}\nolimits [M_{S,t}\ c_t]$.
If the former holds and the latter fails, then the entire nonempty input fiber is insolvable.

When a solvable input exists, the kernel conditions of Theorem 21.4 agree with the following rank equalities:

**Equation (21.11)**

```math
\begin{aligned}
J\text{ is sufficient for judgment}
&\iff \mathop{\mathrm{rank}}\nolimits K_{S,J,t}
       =\mathop{\mathrm{rank}}\nolimits D_{S,t}+\mathop{\mathrm{rank}}\nolimits Q_{J,t},\\
J\text{ is sufficient for numerical correction}
&\iff \mathop{\mathrm{rank}}\nolimits \binom{Q_{J,t}}{B_t}
       =\mathop{\mathrm{rank}}\nolimits Q_{J,t}.
\end{aligned}
```

The second equality is directly the row-space inclusion.
For the first equality, projecting the image of $K_{S,J,t}$ onto the second component $\mathop{\mathrm{im}}\nolimits Q_{J,t}$ is surjective, and its kernel is $\mathop{\mathrm{im}}\nolimits D_{S,t}+B_t\ker Q_{J,t}$.
Hence its rank is $\mathop{\mathrm{rank}}\nolimits Q_{J,t}+\dim(\mathop{\mathrm{im}}\nolimits D_{S,t}+B_t\ker Q_{J,t})$, so the equality is equivalent to $B_t\ker Q_{J,t}\subseteq\mathop{\mathrm{im}}\nolimits D_{S,t}$.
This is precisely the kernel condition for judgment using $\ker Q_{J,t}=\ker L_t\cap\ker O_{J,t}$.

The locus of points where a finite matrix $H$ has rank $r$ is defined by the vanishing of all $(r+1)\times(r+1)$ minors and the nonvanishing of at least one $r\times r$ minor (taking the $0\times 0$ minor to be $1$ when $r=0$).
This is a finite union of locally closed subsets and is therefore constructible.
Collecting all the matrices appearing above across all $S,J$ still yields finitely many matrices, so their common refinement fixing the rank of every matrix gives a finite constructible partition.
On each stratum, the input state and the truth values of Equation (21.11) are constant.
On strata containing a solvable input, the minimum cardinality of a sufficient $J$ equals the optimal value including adaptive procedures by Theorem 21.6.
On all-insolvable strata, the constant output $\bot$ suffices, and on empty-input strata the convention above applies.
This establishes all claims. $\square$

This partition uniformly classifies the problems over residue fields.
Moreover, once a minor is chosen, solving on each piece can be expressed by regular formulas.

**Proposition 21.13 (Regular Solving and Repair on Minor Charts).**
Cover the partition of Theorem 21.12 by finitely many locally closed charts recording a chosen nonvanishing minor for each matrix.
Equip a rank-$r$ chart with the subscheme structure defined by the vanishing of all $(r+1)\times(r+1)$ minors and the invertibility of the chosen $r\times r$ minor.
On the intersections of these charts, a solvable reference input, a representative input consistent with observed values, and a numerical correction for a solvable right-hand side can all be constructed by regular formulas using the inverses of the designated minors.
On a stratum containing a solvable input, when a $J$ sufficient for numerical correction is chosen, acting on the primitive operations by this correction yields an actual repair for every input producing the same answers.

**Proof.**
Suppose a matrix $H$ over a commutative ring has an invertible $r\times r$ submatrix $P$.
Permuting rows and columns to write $H=\left(\begin{smallmatrix}P&Q\\R&S\end{smallmatrix}\right)$ and performing invertible row and column operations yields

**Equation (21.12)**

```math
H\sim
\begin{pmatrix}I_r&0\\0&S-RP^{-1}Q\end{pmatrix}.
```

Each entry of the lower-right block multiplied by $\det P$ is the corresponding $(r+1)\times(r+1)$ minor.
Hence, under the defining equations of the chart, the lower-right block vanishes identically.
This reduction produces bases of the kernel and image, as well as a section onto the image, by regular formulas using $(\det P)^{-1}$.
For an augmented matrix including a right-hand side $c$, if all $(r+1)\times(r+1)$ minors vanish, the lower part of the transformed right-hand side vanishes, so setting free variables to zero yields a regular particular solution.
When $r=0$, we have $H=0$ and $c=0$, and we take zero as the particular solution.

Applying this to $L$ and $M_S$ constructs a nonempty input and a solvable reference input.
Let $y$ be the query answers; a representative input is a particular solution of $Q_Jv=(s,y)$.
The subscheme of answers consistent with this equation is defined by the linear equations setting the lower part of the row-reduced right-hand side to zero, and on it the particular solution $v_y$ depends regularly on $y$ as well.
Next, solve $D_Sh=b_0+Bv_y$ by the same method.
Solvability is the condition that the lower part after row reduction vanishes, and on that vanishing locus the particular solution $h_y$ is regular.
At each residue field where that condition fails, return $\bot$.

On a stratum containing a solvable input, when $J$ is sufficient for numerical correction, expanding the second rank condition of Equation (21.11) by the same row reduction yields a matrix $U_J$ on the chart such that $B=U_JQ_J$.
Indeed, when $Q_J$ is reduced to the form $(I_r\ 0)$, the trailing columns of $B$ stacked below vanish by the vanishing of the higher minors.
Therefore $Q_Jv=Q_Jv_y$ implies $Bv=Bv_y$, so $h_y$ is a common correction for all inputs in that observation fiber.
Finally, set $L_e^{v,h_y}=\iota((h_y)_e)\widetilde L_e(v)$.
By Lemma 11.3 the defect vanishes, and the correction coordinates vanish on fixed and forbidden edges.
Since the inverse construction of Proposition 21.2 and re-identifications $b:h\to h+d^0b$ use the same primitive formulas, the correspondence between obtained solutions and actual repairs is preserved. $\square$

This regular solving is a construction on charts satisfying the explicitly specified determinantal equations.
If one naively reinterprets solvability over residue fields as a section over a nonreduced base, it fails, for instance, for $0h=\varepsilon$ over $A=k[\varepsilon]/(\varepsilon^2)$.
Over the residue field of the unique point the right-hand side is zero, yet no solution exists over $A$.
In this example, the chart equation setting the $1\times 1$ minor of the augmented matrix to zero is $\varepsilon=0$, which accurately captures the condition used in Proposition 21.13.

**Example 21.14 (Specialization of Structure and Infinite Values).**
Let $T=\mathop{\mathrm{Spec}}\nolimits k[t,(1-t)^{-1}]$, with equation $th=v$, a single query candidate $\lambda_t(v)=tv$, and no known information.
This is realized by a one-vertex affine network: take a fixed loop $a(x)=(1-t)x$, a reference repairable loop $\widetilde e(x)=x$, face paths $ea$ and $ae$, and specified comparison $u_v(x)=x+v$.
Substituting the correction $e^h(x)=x+h$ gives $u_v a e^h-e^h a=v-th$, so the face Law coincides with $th=v$.
The kernel transport is the invertible multiplication by $1-t$ on the fixed loop and the identity on the repairable edge.
The query specifies the known scalar multiple $t$ of the face comparison evaluation $u_v(0)=v$ as a single permitted evaluation.
For $t\ne0$, all inputs are solvable so $m_{\mathrm{dec}}=0$, and $v=t^{-1}\lambda_t(v)$ can be recovered from the query so $m_{\mathrm{num}}=1$.
At $t=0$, the input $v=0$ is solvable while $v=1$ is insolvable, yet the query vanishes on both.
Hence at this point both optimal values are $\infty$.
Here $t$ itself is known, and no cost for querying $t$ is counted.

## 21.7 Scope Enlargement and the Two Necessary Information Quantities

**Theorem 21.15 (Scope Enlargement and Unrestricted Linear Queries).**
In the finite-dimensional setting over a field, fix the known information, right-hand side, and query candidates.
For admissible scopes $S\subseteq S'$, if $F_s$ contains an input solvable under $S$, then the families of sets sufficient for judgment satisfy the inclusion $\mathcal J_{\mathrm{dec}}(S)\subseteq\mathcal J_{\mathrm{dec}}(S')$, and $m_{\mathrm{dec}}(S')\le m_{\mathrm{dec}}(S)$.
The families of sets sufficient for numerical correction are equal for both scopes, and their optimal values are also equal.

Furthermore, if the query candidates are all linear functionals $P_{\mathrm{in}}^*$ with unit cost $1$ per evaluation, then for any scope having a solvable reference input we have

**Equation (21.13)**

```math
\begin{aligned}
m_{\mathrm{dec}}(S)
 &=\mathop{\mathrm{rank}}\nolimits (\pi_SB|_{\ker L})
  =\mathop{\mathrm{rank}}\nolimits \begin{pmatrix}D_S&B\\0&L\end{pmatrix}
     -\mathop{\mathrm{rank}}\nolimits D_S-\mathop{\mathrm{rank}}\nolimits L,\\
m_{\mathrm{num}}(S)
 &=\mathop{\mathrm{rank}}\nolimits (B|_{\ker L})
  =\mathop{\mathrm{rank}}\nolimits \binom{L}{B}-\mathop{\mathrm{rank}}\nolimits L.
\end{aligned}
```

**Proof.**
Enlarging the scope by adding columns gives $\mathop{\mathrm{im}}\nolimits D_S\subseteq\mathop{\mathrm{im}}\nolimits D_{S'}$.
Hence $\ker(\pi_SB)\subseteq\ker(\pi_{S'}B)$, so the judgment kernel condition of Theorem 21.4 is preserved from $S$ to $S'$.
The numerical correction condition uses the same $\ker B$ for both scopes, so the families of sufficient sets coincide.
Applying Theorem 21.6 yields the relations among optimal values, including $\infty$.

For any linear map $C$, let $r$ be the dimension of the dual subspace spanned by the rows of $C$ restricted to $N=\ker L$.
The rows of $q$ scalar queries satisfying the kernel condition must span this $r$-dimensional space, so $q\ge r$.
Conversely, choosing $r$ linear functionals forming a basis of this space and extending them from $N$ to $P_{\mathrm{in}}$ gives a sufficient query set.
Hence the optimal value is $r=\mathop{\mathrm{rank}}\nolimits (C|_N)$.
Substituting $C=\pi_SB$ and $C=B$ and applying the same dimension count via projection onto the image as in Theorem 21.12 yields Equation (21.13). $\square$

With a fixed candidate set of queries, the rank in Equation (21.13) remains a lower bound, but need not equal the minimum cardinality among candidates.
For example, let $k=\mathbb F_2$, input $v\in k^3$, candidate queries be only the three coordinate evaluations, and right-hand side be $v_1+v_2+v_3$.
When no correction is permitted, deciding $v_1+v_2+v_3=0$ requires $3$ queries, because flipping any unread coordinate from the zero input changes repairability without changing the answers.
Permitting a $1$-dimensional correction $h$ with $h=v_1+v_2+v_3$ reduces judgment to $0$ queries.
Numerical correction requires $3$ queries under either scope.
By contrast, when all linear functionals are permitted, the sum can be read in a single query.
Therefore, in the fixed-candidate setting, the decrease in judgment cost from enlarging the scope cannot be bounded above solely by the dimension of the added correction space.

The hypothesis of a solvable reference input is also necessary.
For example, for a one-variable input with no known information, $B=1$, and $b_0=0$, even when the correction space is zero the input $0$ is solvable, so the theorem above applies.
On the other hand, if the right-hand side is $(1,v)\in k^2$ and we pass from the zero correction space to the full space, initially all inputs are insolvable so numerical output takes $0$ queries, whereas after enlargement returning the correction $(1,v)$ requires $1$ query.

## 21.8 Nonlinear Judgment Families and Adaptive Queries

In a linear input fiber, the execution sequence on a single solvable input gave a global lower bound.
In families where the unknown input itself determines which coordinate must be read, adaptive queries can require strictly fewer evaluations.

**Proposition 21.16 (Judgment of a Selected Bit).**
For an integer $m\ge2$, let the unknown input be $s\in\{1,\ldots,m\}$ and $b_1,\ldots,b_m\in\mathbb F_2$.
The permitted queries are reading each value $s,b_1,\ldots,b_m$ in $1$ step, and the judgment target is $b_s=0$.
This judgment problem can be constructed from finite primitive operations and a single Law, and the optimal worst-case query count is $2$ adaptively and $m+1$ nonadaptively.

**Primitive Construction and Proof.**
Fix as sorts the singleton set $\mathbf 1$, the set $I=\{1,\ldots,m\}$ equipped with named constants $c_i:\mathbf 1\to I$, and $B=\mathbb F_2$ equipped with its zero element.
Let the unknown primitive unary operations be $\sigma:\mathbf 1\to I$ and $\beta:I\to B$, and set $\sigma(*)=s$ and $\beta(c_i(*))=b_i$.
The required Law is $\beta\sigma=0:\mathbf 1\to B$.
In the solution family where only the identity repair is permitted, inputs satisfying this Law have one repair and all other inputs have none.
The queries are the primitive evaluations $\sigma(*)$ and $\beta(c_i(*))$, and every input in $I\times B^m$ is realized.

The adaptive upper bound is achieved by the procedure that first reads $s$, and if the answer is $i$, next reads $b_i$.
Zero queries cannot distinguish two inputs with the same $s=1$ differing only in $b_1$. One query is also insufficient: if the sole query is $s$, two inputs with the same $s$ differing only in $b_s$ cannot be distinguished; if the sole query is $b_i$, choosing $j\ne i$, setting $s=j$, and varying only $b_j$ produces two indistinguishable inputs with different truth values.
Hence the adaptive optimum is $2$.

Any nonadaptive sufficient set must contain every $b_i$, since if $b_i$ is omitted, fixing $s=i$ and varying only $b_i$ yields two inputs with identical answers.
Furthermore, $s$ is also necessary: for the same bit table with $b_1=0,b_2=1$, one must distinguish $s=1$ from $s=2$.
Since reading all $m+1$ values suffices, the nonadaptive optimum is $m+1$. $\square$

The input set and output condition of this example differ from the affine-linear fibers of Setting 21.11.
The gap between the two optimal values arises because, while preserving a Law specified by composition of primitive operations, the query history selects the next input position to inspect.

## 21.9 Frozen Scopes and the Three-Term Conservation Law

Using the same scoped complex as in Chapter 11, we partition the coordinates of frozen edges into three parts: re-identification parameters, isomorphism classes of repairs, and information necessary for judgment.

**Theorem 21.17 (Three-Term Conservation Law).**
Consider the finite-dimensional case over a field, and set $V=C_{\mathsf E}^1$, $U=C_S^1$, $G=\mathop{\mathrm{im}}d^0$, and $Z=\ker d^1$. Suppose the unknown defect $\delta$ ranges over all of $\mathop{\mathrm{im}}d_{\mathsf E}^1$, and the known information consists only of this membership condition and the structural data. Permit exact evaluation of all linear functionals on this input space, counting each functional evaluation as unit cost. Letting $m_{\mathrm{dec}}(S)$ denote the optimal worst-case query count for deciding repairability under admissible scope $S$, we have

```math
m_{\mathrm{dec}}(S)
=\dim\frac{\mathop{\mathrm{im}}d_{\mathsf E}^1}
                 {\mathop{\mathrm{im}}d_S^1},
```

```math
\dim(C_{\mathsf E}^0/C_S^0)
+\bigl(\dim H^1(C_{\mathsf E})-\dim H^1(C_S)\bigr)
+m_{\mathrm{dec}}(S)
=\sum_{e\in\mathsf E\setminus S}\dim A_{t(e)}.
```

In the case of finite abelian groups of a common exponent $m$, the same groups and maps satisfy

```math
|C_{\mathsf E}^0/C_S^0|\,
\frac{|H^1(C_{\mathsf E})|}{|H^1(C_S)|}\,
\left|\frac{\mathop{\mathrm{im}}d_{\mathsf E}^1}
                 {\mathop{\mathrm{im}}d_S^1}\right|
=\prod_{e\in\mathsf E\setminus S}|A_{t(e)}|
```

where the third factor is the order of the residual obstruction group for repairability.

**Proof.**
Since $G\subseteq Z$, the space $V/U$ of frozen coordinates admits a three-step filtration of subgroups

```math
0\subseteq(G+U)/U\subseteq(Z+U)/U\subseteq V/U
```

We compute the three successive quotients in order. By the definition of $C_S^0$ as the preimage under the differential $d^0$,

```math
(G+U)/U\simeq G/(G\cap U)\simeq C_{\mathsf E}^0/C_S^0.
```

Using the injection $H^1(C_S)\hookrightarrow H^1(C_{\mathsf E})$ from Chapter 11, the second quotient is

```math
(Z+U)/(G+U)
\simeq Z/(G+(Z\cap U))
\simeq H^1(C_{\mathsf E})/H^1(C_S).
```

Finally, $d^1$ induces a surjection $V\to d^1V/d^1U$ whose kernel is $Z+U$, so the third quotient is $d^1V/d^1U$. In the finite-dimensional case adding the three dimensions, and in the finite-group case multiplying the three orders, gives the dimension or order of $V/U$. Since $U$ contains all coordinates of admissible edges, $V/U=\bigoplus_{e\in\mathsf E\setminus S}A_{t(e)}$, yielding the displayed right-hand sides.

For the query count over a field, repairability is the vanishing of the quotient map $q_S:d^1V\to d^1V/d^1U$. Since the zero input is solvable, Theorem 21.6 applies. The linear span of any sufficient set of queries must contain the image of $q_S^*$, so fewer than $\dim(d^1V/d^1U)$ queries cannot suffice. Conversely, querying a basis of that image determines repairability. This gives the same lower bound for adaptive procedures as well. For finite groups, unless query codomains and costs are specified separately, we do not identify group order with query count and instead state the multiplicative identity above. $\square$

By Theorem 11.23, the dual of the second term is a quotient of dual cycles supported on the frozen part. The first term is the reduction in admissible re-identification parameters, not a reduction in the automorphism group $H^0(C_S)$ itself. When queries are restricted to a fixed candidate set, one uses the minimal sufficient sets of Theorem 21.6 and does not unconditionally replace the third term by that restricted optimum.

**Example 21.18 (Conserved Quantities in Finite Transformation Networks).**
In the network over $\mathbb F_3$ of Examples 11.14 and 21.7, we have $C^0_{\mathsf E}=0$, $V=\mathbb F_3^4$, and $d^1(u,h,z,w)=(u+z,u-z+w)$. Here $\dim H^1(C_{\mathsf E})=2$, and the conserved quantities for each scope are as follows:

| Admissible scope $S$ | Drop in re-id parameters | Isomorphism-class dim. gap | $m_{\mathrm{dec}}(S)$ | Frozen coordinates |
| --- | --- | --- | --- | --- |
| $\varnothing$ | 0 | 1 | 1 | 2 |
| $\{b\}$ | 0 | 1 | 0 | 1 |
| $\{c\}$ | 0 | 1 | 0 | 1 |
| $\{b,c\}$ | 0 | 0 | 0 | 0 |

For the empty scope, repairability is $y-x=0$, so when all linear functionals are permitted a single query $y-x$ suffices. If only coordinate queries $x,y$ are permitted, the optimum is $2$, showing that the unrestricted-query hypothesis in the conservation law is actually used. Viewed as finite groups, the multiplicative identity reads $1\cdot3\cdot3=9$ for the empty scope, $1\cdot3\cdot1=3$ for a single-edge scope, and $1=1$ for the full scope.

In the two-edge path of Example 11.15, $V=\mathbb F_3^2$, $d^0(t)=(t,-t)$, and $d^1=0$. The full-scope $H^1$ is $1$-dimensional, and the three terms for empty, single-edge, and full scopes are $(1,1,0)$, $(1,0,0)$, and $(0,0,0)$, respectively. In the finite-group identity we get $3\cdot3\cdot1=9$ and $3\cdot1\cdot1=3$. Even with no obstruction to repairability, freezing acts on both re-identification parameters and isomorphism classes.

Furthermore, in the shear of Example 11.16, for the full scope $\dim C^0=4$, $\dim\ker d^0=1$, and $\dim H^1=1$. The three terms are $(3,1,0)$ for the empty scope and $(2,0,0)$ for a single-edge scope, while $H^0\simeq\mathbb F_3$ remains unchanged across all scopes.

In the problem of recovering a designated target repair, one retains as output not merely repairability, but the fiber of Theorem 11.21 in Chapter 11. Its existence obstruction, torsor of isomorphism classes, and full automorphisms are all computed by the mapping cone of the same $F_S$. When a comparison also preserves inputs, queries, and outputs, the categorical equivalence of Theorem 11.22 transports procedures returning the entire repair. To return a specific numerical correction strictly, one uses not only isomorphism with the target, but also the two equations for designated corrections from Chapter 16.

Finally, we note the connection to the reconstruction theorems of the next chapter.
When a categorical equivalence of families of all solutions preserves known information, queries, and output correspondences, each query in a procedure on one side can be sent to a query returning the same answer, and the final output can be transported along the comparison.
Because execution length and correctness are preserved by induction at every step, if an inverse comparison also exists then the optimal query counts coincide.
However, an output specification that returns concrete numerical vectors verbatim requires a comparison preserving the correspondence of those vectors themselves; a comparison preserving only isomorphism classes of solutions cannot substitute for it.
In the next chapter, we construct such comparisons of families of all solutions directly from local primitive readouts.

## 21.10 Weighted Observation of Finite Candidates

**Setting 21.19 (Candidates, Output, and Query Costs).**
Let the candidate set $U$ consistent with known information and the query set $J_0$ be finite. Let the required output be $p:U\to P$, the exact queries be $q_j:U\to Y_j$, and their costs be $c_j\in[0,\infty)$. Candidates are enumerated from finite data satisfying the primitive Laws, and $q_j$ and $p$ are obtained by evaluating those data.

A static set $J\subseteq J_0$ is said to be **sufficient for the output** if for all $u,v\in U$, having $q_j(u)=q_j(v)$ for all $j\in J$ implies $p(u)=p(v)$. An adaptive procedure is a deterministic procedure choosing the next query or final output from known information and answers received so far, required to halt in finitely many steps and return the correct $p$ on every input. Costs add $c_j$ each time query $j$ is executed, including repetitions of the same query. The worst-case cost on the empty candidate set is $0$. The optimality equations below hold for real costs; for finite-time computability claims, input costs are taken to be nonnegative rational numbers.

**Theorem 21.20 (Static Hitting Sets and Adaptive Optimal Cost).**
For each pair of candidates with $p(u)\ne p(v)$, set

```math
E_{u,v}=\{j\in J_0:q_j(u)\ne q_j(v)\}.
```

A static query set $J$ is sufficient for the output if and only if it intersects every $E_{u,v}$. Consequently, the minimum static cost is

```math
\min_{J\subseteq J_0,\ \forall u,v:\ p(u)\ne p(v),\
                J\cap E_{u,v}\ne\varnothing}\ \sum_{j\in J}c_j
```

where the value is $\infty$ if no candidate $J$ exists.

On the other hand, the optimal adaptive worst-case cost $V(A)$ for a candidate subset $A\subseteq U$ is given by the recursion: $V(A)=0$ if $A$ is empty or $p|_A$ is constant; otherwise,

```math
V(A)=\min_{\substack{j\in J_0\\|q_j(A)|\ge2}}
       \left(c_j+\max_{y\in q_j(A)}V(A\cap q_j^{-1}(y))\right),
```

with the empty minimum defined as $\infty$. This recursion references only proper subsets and therefore terminates, and whenever the value is finite it constructs a decision tree achieving it. Given the input tables and nonnegative rational costs, both the static and adaptive values can be computed in finite time.

**Proof.**
If a static $J$ is sufficient, no two candidates with different outputs can agree on all answers in $J$; hence $J$ intersects every $E_{u,v}$. Conversely, under this intersection condition, all candidates sharing an answer vector have the same output, so that value can be returned. Enumerating the finitely many subsets $J$ yields the minimum cost. An empty hyperedge $E_{u,v}$ witnesses a pair of candidates indistinguishable even using all queries.

Suppose at some stage of an adaptive procedure the remaining candidate set is $A$. Any query $j$ for which $q_j|_A$ is constant has an already predictable answer and can be omitted without increasing worst-case cost (since costs are nonnegative). A procedure that halts in finitely many steps on all inputs forms a finite decision tree as the union of finitely many finite execution paths. Hence the first useful query in a tree deciding a nonconstant output strictly partitions $A$, and by induction the cost after answer $y$ is at least $V(A\cap q_j^{-1}(y))$. This yields the lower bound of the recursion.

Conversely, if the recursion value is finite, choose a $j$ attaining the minimum and attach to each answer $y$ the optimal tree inductively constructed for the proper subset $A\cap q_j^{-1}(y)$; this achieves the recursive cost. If every splitting query has an insolvable child, the worst-case cost is $\infty$ and no correct finite tree exists. With finite tables and rational numbers, partitioning, comparison, and addition are effective, so the computation terminates. $\square$

**Theorem 21.21 (Weighted Kernel Condition for Affine Families).**
Take the nonempty fiber $F_s$ and finite query set $J_0$ of Theorem 21.6, and assign costs $c_j\ge0$. When a solvable input exists, the optimal worst-case cost of a deterministic procedure halting on all inputs is

```math
\min_{\substack{J\subseteq J_0\\N\cap\ker O_J\subseteq\ker C}}
       \sum_{j\in J}c_j,\qquad
 C=\pi_SB_{\mathrm{in}}\ \text{ or }\ B_{\mathrm{in}}
```

where the former is for judgment and the latter is for numerical correction. If no sufficient set exists the value is $\infty$, and if all inputs are insolvable the optimal cost is $0$.

**Proof.**
Take the execution of any correct procedure on a solvable input $v_*$, and let $J$ be the set of indices queried in that execution. By the same identical-answer argument as in Theorem 21.6, $N\cap\ker O_J\subseteq\ker C$ is necessary. Since the cost of this execution is at least the deduplicated sum $\sum_{j\in J}c_j$, the displayed expression is a lower bound. Conversely, querying a minimum-cost sufficient subset among the finitely many subsets once each and returning the output of Theorem 21.4 achieves the upper bound. The cases with no sufficient set and with all inputs insolvable follow from the proof of Theorem 21.6 verbatim. $\square$

For general outputs on finite candidates, adaptivity reduces cost. In the $m\ge2$ bit example of Proposition 21.16, if the selector index has cost $c_s$ and each bit has cost $c_i>0$, static observation requires all queries and costs $c_s+\sum_i c_i$, whereas the adaptive procedure reading the index first and then the selected bit has worst-case cost $c_s+\max_i c_i$. By contrast, in the affine families of Theorem 21.21, a single execution through a solvable input forces a globally sufficient static set, so no such improvement occurs.

## 21.11 Observation Sufficiency for Integer Affine Repairs

Over a field, whether a right-hand side lies in the image of corrections can be decided by linear equalities. Over the integers, a right-hand side lying in the same rational subspace can still be unrepairable due to divisibility conditions. We read this difference off from the input family and the kernel of observations.

**Setting 21.22 (Integer Input Family and Concrete Output).**
Fix integer matrices $D:\mathbb Z^p\to\mathbb Z^q$, $B:\mathbb Z^n\to\mathbb Z^q$, and a vector $b_0\in\mathbb Z^q$, and consider

**Equation (21.14)**

```math
Dh=b_0+Bv,\qquad v\in F_s=v_0+N,\qquad N\le\mathbb Z^n
```

For algorithms, we supply a finite generating set of $N$. This setting also arises from Construction 21.1 when the projection kernels are finite free $\mathbb Z$-modules and the fixed linear parts are invertible integer matrices. The recursion for path translations and the extraction of defects are closed under integer addition and multiplication, and each repair $h$ returns as an integer translation applied to the same primitive operations.

The output is a concrete integer vector $h$ or the insolvability symbol $\bot$, with validity defined in the same form as Equation (21.4). An observation $O_J:\mathbb Z^n\to G_J$ is a homomorphism to an abelian group; this includes products of integer linear readouts as well as congruence readouts reducing integer linear values modulo positive integers. Sufficiency is defined on the actual observation image $O_J(F_s)$.

**Theorem 21.23 (Two Kernel Conditions for Integer Repairs).**
When $F_s$ contains a solvable input $v_*$,

**Equation (21.15)**

```math
\begin{aligned}
O_J\text{ is sufficient for judgment}
&\iff B(N\cap\ker O_J)\subseteq\mathop{\mathrm{im}}_{\mathbb Z}D,\\
O_J\text{ is sufficient for concrete integer output}
&\iff N\cap\ker O_J\subseteq\ker_{\mathbb Z}B.
\end{aligned}
```

Fixing a finite set of query candidates with nonnegative costs, the optimal worst-case cost of a deterministic procedure halting on all inputs equals the minimum cost of a static set $J$ satisfying the corresponding kernel condition, or $\infty$ if no sufficient set exists.

**Proof.**
If $n\in N\cap\ker O_J$, then $v_*$ and $v_*+n$ have the same observation value. If judgment is sufficient, both are solvable, and subtracting two integer solutions yields $Bn\in\mathop{\mathrm{im}}_{\mathbb Z}D$. Conversely, under this inclusion, for any $v,w$ with the same observation value, the difference of right-hand sides $B(v-w)$ lies in the integer image of $D$, so one is solvable if and only if the other is.

If concrete output is sufficient, the same integer vector $h$ must be returned for $v_*$ and $v_*+n$, whence $Dh=b_0+Bv_*=b_0+B(v_*+n)$ gives $Bn=0$. Conversely, under the second kernel condition, the right-hand side is identical across each observation fiber: return $\bot$ if it has no integer solution, and return one integer solution if it has one. Selecting an integer solution can be done uniformly by the invariant-factor decomposition of the next section.

The lower bound on optimal cost comes from the execution of any correct procedure on $v_*$. Letting $J$ be the set of indices read in that execution, every direction in $N\cap\ker O_J$ reproduces the same answer sequence. Judgment must preserve solvability and concrete output must preserve the returned $h$, so the necessity proofs above yield the corresponding kernel conditions. Since costs are nonnegative, the cost of this execution is at least the deduplicated cost of $J$. Conversely, reading a sufficient $J$ once each and returning the common fiberwise output achieves the upper bound. $\square$

When no solvable reference input exists, there is a zero-cost procedure returning $\bot$ on all inputs, so necessity in Equation (21.15) is not imposed. Empty input families are also distinguished separately. When a solvable input is present, the same lower-bound proof works for both integer linear readouts and congruence readouts.

## 21.12 Free Obstructions and Congruence Obstructions via Invariant Factors

**Lemma 21.24 (Integer Elimination and Construction of All Solutions).**
For an integer matrix $D$, one can construct by finite computation invertible integer matrices $U,V$ and positive integers $d_1\mid d_2\mid\cdots\mid d_r$ such that

**Equation (21.16)**

```math
UDV=\operatorname{diag}(d_1,\ldots,d_r,0,\ldots,0).
```

The equation $Dh=b$ is solvable if and only if $d_i\mid(Ub)_i$ ($i\le r$) and $(Ub)_i=0$ ($i>r$). When solvable, all solutions are given by

```math
h=Vy,\qquad y_i=(Ub)_i/d_i\ (i\le r),
\qquad y_{r+1},\ldots,y_p\in\mathbb Z.
```

**Proof.**
Swapping rows or columns, negating rows or columns, and adding integer multiples of one row or column to another are invertible over $\mathbb Z$; we record their products. Move a positive pivot from the nonzero remaining submatrix to the upper-left corner. If any entry in the same row or column is not divisible by the pivot, replacing it with the remainder of Euclidean division strictly decreases the positive pivot. Entries divisible by the pivot are zeroed out by row and column additions.

After clearing the first row and first column, if any entry in the remaining block is not divisible by the pivot, add its row to the first row. The pivot in the first column is unchanged while a nondivisible entry appears in the first row, allowing Euclidean division to strictly decrease the pivot again. Since a strictly decreasing sequence of positive integers terminates in finitely many steps, the pivot eventually divides all remaining entries.

Zero out the first row and first column, and apply the same procedure to the remaining block. Every remaining entry is a multiple of the first pivot, and elementary integer operations preserve this property; hence the next pivot is a multiple of the previous one. By induction on matrix size we obtain Equation (21.16) (doing nothing for the zero matrix). Substituting $h=Vy$ turns the system into a diagonal equation, yielding the divisibility conditions, the zero-row conditions, and the displayed general solution. $\square$

From this computation one can construct a basis of the kernel of an integer matrix, decide membership in its image, and solve integer linear conditions imposed on finitely generated lattices. An integer basis of the image itself is obtained by inverting the invariant-factor decomposition of a generating matrix. The algorithms for integer affine presentations in Chapter 20 also use this finite computation.

**Theorem 21.25 (Decomposition of Obstructions, Congruence Observations, and Refutation Pairs).**
In Setting 21.22, choose Equation (21.16) and set

**Equation (21.17)**

```math
\Gamma_D=\bigoplus_{i=1}^r\mathbb Z/d_i\mathbb Z
             \oplus\mathbb Z^{q-r},\qquad
\omega_D(b)=\bigl((Ub)_i\bmod d_i,\ (Ub)_{i>r}\bigr).
```

This map induces an isomorphism from the cokernel $\mathbb Z^q/\mathop{\mathrm{im}}D$ onto $\Gamma_D$. Consequently, for $M_J=N\cap\ker O_J$, the kernel condition for judgment decomposes into

```math
(UBM_J)_i\subseteq d_i\mathbb Z\quad(i\le r),
\qquad (UBM_J)_i=0\quad(i>r).
```

If the free component of the right-hand side vanishes across the entire input family—that is, $(U(b_0+Bv_0))_{i>r}=0$ and $(UBN)_{i>r}=0$—then repairability is decided solely by finitely many congruence readouts $(UBv)_i\bmod d_i$ ($i\le r$), adding the known constant $(Ub_0)_i$ to each value and testing for zero.

Moreover, given integer matrices, a finite generating set of the lattice, and integer linear or congruence queries, one can decide the existence of a solvable input. When a solvable input exists, one can decide both sufficiency conditions and, whenever a condition fails, compute a two-point refutation pair by finite computation. When no solvable input exists, one can return insolvable without any observation.

**Proof.**
Reducing each nonzero diagonal entry modulo multiples of $d_i$ and keeping the zero-row entries unchanged yields Equation (21.17). Since $U$ is invertible over $\mathbb Z$, this correspondence is bijective on the quotient. Hence the first condition of Theorem 21.23 coincides with the vanishing of the displayed free and congruence components. If the free component of the right-hand side vanishes identically on the input family, only the congruence components remain.

We give the effective construction. Write $N=\mathop{\mathrm{im}}T$. To search for a solvable input, solve over $\mathbb Z$ the system

```math
[D\ \ -BT]\binom{h}{z}=b_0+Bv_0.
```

If solvable, we obtain $v_*=v_0+Tz$; if insolvable, every input in the family is insolvable.

For integer linear readouts, $M_J$ is obtained by mapping the integer kernel of $O_JTz=0$ through $T$. A congruence condition $az=0\bmod d$ is written as $az-dw=0$ with a fresh integer variable $w$ and adjoined to the same integer kernel computation. For each resulting generator $n$ of $M_J$, we test membership of $Bn$ in $\mathop{\mathrm{im}}D$ or whether $Bn=0$.

If the judgment condition fails, we can choose a generator $n\in M_J$ with $Bn\notin\mathop{\mathrm{im}}D$; then $v_*$ and $v_*+n$ have the same observation value, with the former solvable and the latter insolvable. If the concrete-output condition fails, we choose a generator with $Bn\ne0$; no common integer solution exists for those two points because their right-hand sides differ. If every generator satisfies the condition, then all integer linear combinations do as well, establishing sufficiency.

When executing a sufficient observation, we find one representative input consistent with the answers by the same integer equation, and solve its right-hand side via invariant-factor decomposition. By Theorem 21.23, the resulting judgment or integer vector is valid for the actual unknown input. $\square$

**Example 21.26 (Parity, Numerical Output, and Free Obstructions).**
Consider the equation $2h=v$ with input family $v\in\mathbb Z$. Repairability is determined by $v\bmod2$, yet $v=0$ and $v=2$ share the same residue while having solutions $h=0$ and $h=1$, respectively, so no common integer solution can be returned from the residue alone. Reading the integer value $v$ allows returning $v/2$ when even and $\bot$ when odd.

Even when the free cokernel is nonzero, if the input does not move in that component then congruence readouts alone suffice. For example, for

```math
D=\binom{2}{0},\qquad b_0+Bv=\binom{v}{0}
```

the cokernel is $\mathbb Z/2\mathbb Z\oplus\mathbb Z$, yet the obstruction in the free component is always zero. On the other hand, for $0h=v$ with $v\in\mathbb Z$, finitely many fixed congruence readouts cannot decide repairability: taking a positive common multiple $m>0$ of all moduli, $v=0$ and $v=m$ yield identical answers while only the former is solvable.

The integer obstructions of Section 16.12 in Chapter 16 and Appendix C.5 test repairability of a given right-hand side by finite arithmetic. This section varies that right-hand side over a family of unknown inputs and determines which observations are required to distinguish its free and congruence components.

## 21.13 Translation Corrections and Concrete Overwrite Replacements

Adding a correction value to an existing operation and respecifying the operation itself by a concrete value require different outputs. In the latter case, one may avoid reading unknown coefficients of replaced edges, while in other cases one may lose a cancellation of unknown components that originally held.

**Construction 21.27 (Effective Input Matrix After Overwriting).**
Take a finite affine network as in Construction 21.1, with common projection kernel a finite free module $R^d$ and fixed linear parts $M_e\in\operatorname{GL}_d(R)$. The actual edges and specified face comparisons are $\widetilde L_e(v)(x)=M_ex+t_e^0+T_ev$ and $u_f(v)=\tau_{c_f^0+C_fv}$.

Let $S$ be the set of candidate edges permitted to change, and let $K\subseteq S$ be the subset actually overwritten. (In this section $K$ denotes an edge set, distinct from the cellular presentation $K$ of Construction 21.1.) Fixed edges are not included in $K$. Assigning concrete values $a_e\in R^d$ to the overwritten edges, we set

**Equation (21.18)**

```math
L_e^{K,a}(v)(x)=
\begin{cases}
M_ex+a_e,&e\in K,\\
M_ex+t_e^0+T_ev,&e\notin K.
\end{cases}
```

Although $a_e$ may be chosen from observation results, no unobserved $v$ may remain as a free variable in the output.

A path $w=e_1\cdots e_m$ traverses edges in this order, with corresponding map composition $L_w=L_{e_m}\circ\cdots\circ L_{e_1}$. From the recursion $t_{we}=M_et_w+t_e$ of Construction 21.1, the translation component is

```math
t_w=\sum_{j=1}^m M_{e_m}\cdots M_{e_{j+1}}t_{e_j}
```

with the empty product taken to be the identity matrix. In the difference $t_{\ell_f}-t_{r_f}$ of face $f$, write $H_{f,e}$ for the matrix multiplying the translation of edge $e$ (summing over all occurrences if the same edge appears multiple times). Matching the sign of the defect $\delta_f=c_f+t_{\ell_f}-t_{r_f}$ in Construction 21.1, define

**Equation (21.19)**

```math
\begin{aligned}
(D_K)_{f,e}&=H_{f,e}\quad(e\in K),\\
(b_K)_f&=-c_f^0-\sum_{e\notin K}H_{f,e}t_e^0,\\
(B^{(K)})_f&=-C_f-\sum_{e\notin K}H_{f,e}T_e.
\end{aligned}
```

**Theorem 21.28 (Concrete Replacements and Necessary Observations).**
The overwrite of Construction 21.27 satisfies all face Laws if and only if

**Equation (21.20)**

```math
D_Ka=b_K+B^{(K)}v.
```

This correspondence gives a bijection between all concrete replacement values on the specified set $K$ satisfying the Laws and all solutions of the equation.

Suppose $R$ is a field or the ring of integers, and the nonempty affine input family $F_s=v_0+N$ contains a solvable input. Using the same query candidates, sufficiency for concrete overwrite output coincides with

**Equation (21.21)**

```math
N\cap\ker O_J\subseteq\ker B^{(K)}.
```

Hence a common overwrite without observation is possible if and only if $B^{(K)}N=0$. When all inputs are insolvable, the zero-observation output is $\bot$.

**Proof.**
The translation component of the empty path is zero. Appending an edge $e$ to the end of a path $w$ left-multiplies all prior terms by $M_e$ and adds $t_e$ at the end; induction yields the displayed formula for $t_w$. Substituting Equation (21.18) for each edge and expanding the face defect $c_f(v)+t_{\ell_f}(v)-t_{r_f}(v)$, the constant part, the input part from unreplaced edges, and the replacement-value part are respectively $-(b_K)_f$, $-(B^{(K)})_fv$, and $(D_Ka)_f$. Thus vanishing of the defect is literally Equation (21.20).

Since $a_e$ is the value of the replaced edge evaluated at the origin, it is uniquely recovered from the edge family. Fixed and forbidden edges retain their original operations, and linear parts and projections remain fixed. Therefore the displayed correspondence recovers all primitive replacement solutions. If additional affine admissibility conditions are imposed, their equations are adjoined as rows of the same system, and the kernel condition below is applied to the extended $D_K,b_K,B^{(K)}$.

Applying Theorem 21.4 over a field and Theorem 21.23 over the integers to Equation (21.20) yields Equation (21.21). When there are no queries, the kernel is the full input direction space $N$, giving the final equivalence. $\square$

When linear parts are also chosen and overwritten, one substitutes the chosen matrices into path products to rebuild $H_{f,e}$. Then $D_K,b_K,B^{(K)}$ depend on that choice as well, while preserving the condition that linear parts match on faces. For each fixed choice of matrices the same derivation applies, but distinct choices are not judged by a single fixed-matrix kernel condition; outputs that include the choice itself are treated via the common-candidate validity relation of Chapter 20.

**Example 21.29 (Persistence of Unknown Components and Loss of Cancellation).**
First, let $f_v(x)=x+v$ and $g_a(x)=x+a$, requiring $g_a\circ f_v=\mathrm{id}$. Overwriting only the second stage leaves the condition $a=-v$, so the upstream unknown component persists. Overwriting both edges allows setting both to the identity map. More generally, if every edge carrying an unknown internal component is replaced and the input coefficients of the remaining edges and face comparisons vanish on $N$, then Equation (21.19) gives $B^{(K)}N=0$; provided a solvable reference input exists, the replacement at that reference works uniformly for all inputs.

Next, over $\mathbb F_2$, consider two parallel edges $f_v(x)=x+v,\ g_v(x)=x+v$ with Law $f=g$. Take the single query candidate reading $v$ at cost $1$, permitting overwrites by translations with the same linear part.

| Mandatory overwrite set $K$ | Law condition | Optimal observation cost |
| --- | --- | --- |
| $\varnothing$ | $v=v$ | 0 |
| $\{f\}$ | $a_f=v$ | 1 |
| $\{f,g\}$ | $a_f=a_g$ | 0 |

In the middle row, there is no common replacement value for $v=0,1$, so $1$ observation is required. In the last row, both can be set to zero. Thus the cost as the mandatory overwrite set grows is $0\to1\to0$. By contrast, translation correction on the same inputs gives $h_f-h_g=0$, which is solved by setting all permitted corrections to zero. This reflects the difference between correction values added to original inputs and concrete values written directly onto edges.

**Proposition 21.30 (Observation Comparison Between Specified Overwrite Sets).**
As in Theorem 21.28, let $R$ be a field or the ring of integers. Take two specified sets $K,K'$ for the same input family $F_s=v_0+N$, assuming both admit a solvable input.

If

```math
\ker(B^{(K)}|_N)\subseteq\ker(B^{(K')}|_N),
```

then every query set sufficient for concrete output on $K$ is also sufficient on $K'$. Consequently, for the same finite query candidates and nonnegative costs, the optimal observation cost for $K'$ is at most that for $K$.

Conversely, if this inclusion of sufficient sets holds for every finite family of linear query candidates, then the displayed kernel inclusion holds. Over a field, when arbitrary linear functionals are permitted at cost $1$, the optimal query count is $\operatorname{rank}(B^{(K)}|_N)$.

**Proof.**
Composing inclusions in Equation (21.21) gives the forward direction. For the converse, take the finite query family reading each coordinate of $B^{(K)}v$; this family is sufficient for $K$, hence by hypothesis also sufficient for $K'$, and Equation (21.21) gives the desired kernel inclusion. Over a field, the final equality follows from the upper bound of reading a basis of the row space of $B^{(K)}|_N$ and the lower bound from the kernel condition of Theorem 21.6. $\square$

## 21.14 Joint Optimization of Admissible Scope and Observation Cost

We distinguish the problem of replacing all edges in a fixed designated set from the problem of choosing which edges to replace within an admissible scope. In the latter problem, whenever previous repairs remain valid, enlarging the scope works to reduce observation cost.

**Definition 21.31 (Replacements Chosen Within a Scope).**
Fix an input family $U$ and query candidates with costs. A repair output for an admissible scope $S$ is a pair $(K,a)$ with $K\subseteq S$, deemed valid on input $v$ when substituting it satisfies the primitive Laws and the fixed and admissibility conditions. The insolvability output $\bot$ is valid if and only if no $K\subseteq S$ admits a valid replacement. Write $\operatorname{Solv}_S\subseteq U$ for the set of solvable inputs.

For each set $K$ with fixed concrete coefficients, validity is generated by the equation of Construction 21.27. Even when $K$ itself is chosen after querying, a single common pair $(K,a)$ must be returned for all inputs in each observation fiber.

**Theorem 21.32 (Monotonicity by Preservation of Correct Strategies).**
Let $S\subseteq S'$, and assume that every pair $(K,a)$ admissible under $S$ is also admissible under $S'$ with the same primitive operations, fixed conditions, and Laws. Then $\operatorname{Solv}_S\subseteq\operatorname{Solv}_{S'}$.

If the two solvable sets are equal, then any correct procedure for $S$ remains a correct procedure for $S'$ without changing either queries or outputs. Hence neither the static nor the adaptive optimal observation cost increases. In particular, this condition holds whenever every input in $U$ is solvable under $S$.

**Proof.**
Send each repair output $(K,a)$ unchanged to the larger scope. Since $K\subseteq S'$ and neither the concrete replacement values on edges nor the evaluation of primitive Laws changes, validity is preserved, yielding the inclusion of solvable sets.

When the solvable sets are equal, on inputs where a repair is returned the same pair remains valid, and on inputs where $\bot$ is returned the input remains insolvable in the larger scope. Because the queries are unchanged, the answer sequences of a deterministic procedure are identical, and both termination and cost on every input remain unchanged. Comparing optimal values gives the claim. $\square$

**Example 21.33 (Re-examination of Insolvability Outputs).**
For an input $t$ over $\mathbb F_2$, consider repair conditions on two independent faces: $a=1$ and $0=t$. Only one edge of the first face is a candidate for modification, while edges of the second face are never modified. This is realized by a translation network with identity fixed linear parts, first-face residual $a-1$, and second-face residual $t$.

When the admissible scope is empty, the first equation becomes $0=1$, so $\bot$ is returned for all inputs at cost $0$. When the first-face edge is permitted, one must return $a=1$ for $t=0$ and $\bot$ for $t=1$. With a single query candidate reading $t$ at cost $1$, the optimal observation cost rises to $1$. Inclusion of repair outputs alone does not preserve the validity of previous insolvability outputs.

**Theorem 21.34 (Pareto Optimization of Scope and Observation Cost).**
Let $\mathcal S$ be a finite family of candidate scopes, $J_0$ a finite set of queries, $w(S)\ge0$ scope costs, and $c_j\ge0$ query costs. Assume that for each $(S,J)$ one can decide the existence of a procedure returning a common valid output, and construct such a procedure when it exists. Take all costs to be nonnegative rational numbers.

Assign to each sufficient pair the cost pair $(w(S),c(J))$, where $c(J)=\sum_{j\in J}c_j$. Such a pair is **Pareto minimal** if there is no other sufficient pair with both components less than or equal and at least one strictly smaller. For each scope, compute

**Equation (21.22)**

```math
m(S)=\min\{c(J):J\subseteq J_0,\ (S,J)\text{ is sufficient}\}
```

with the empty minimum set to $\infty$. The Pareto-minimal cost pairs coincide with the pairs $(w(S),m(S))$ having finite $m(S)$ that are not dominated by any other such pair. All of them, as well as a minimizer of $\alpha w(S)+\beta c(J)$ for any specified positive rational weights $\alpha,\beta$, can be constructed by finite computation. The case where no sufficient pair exists is also decidable.

The decision and construction hypotheses are satisfied by either of the following inputs:

1. Finite affine presentations over a field or $\mathbb Z$ when overwriting all edges of a designated set, with queries given by finite matrices representing linear readouts over a field, or integer linear or congruence readouts over $\mathbb Z$.
2. Finite tables of inputs and query values together with finitely many edge sets and, for each edge set, finite affine repair equations over a field or $\mathbb Z$, when choosing an overwrite subset within an admissible scope.

Computations over a field assume effective field operations and zero testing; integer input families supply a finite generating set of the direction subgroup.

**Proof.**
In the first case, test nonemptiness of the input family first; if empty, return a $0$-query procedure satisfying correctness vacuously on the empty set. If nonempty, test for a solvable input; if all inputs are insolvable, return $\bot$. If a solvable input exists, decide sufficiency by the kernel condition of Theorem 21.28. These checks and the construction of consistent representative inputs and particular solutions use Gaussian elimination (Proposition 21.9) over a field and integer solving (Theorem 21.25) over $\mathbb Z$.

In the second case, partition the finite input table into fibers by observation values. On each fiber, if all inputs are insolvable for every admissible subset, return $\bot$. Otherwise, test each $K\subseteq S$ in turn by combining the equations for all inputs in the fiber into a single simultaneous system in the same unknown $a$. If solvable, that common solution together with $K$ is a valid output; if insolvable for every $K$, then that observation fiber admits no common valid output. Since inputs and edge sets are finite and each simultaneous system is solved by finite matrices, both decision and output construction terminate.

Thus all finitely many pairs $(S,J)$ can be checked. If a sufficient pair has cost $c(J)>m(S)$, it is dominated by a minimum-cost pair for the same scope. Conversely, if a sufficient pair dominates $(w(S),m(S))$, then minimizing query cost for that dominating scope also dominates $(w(S),m(S))$. Therefore comparing pairs within the displayed finite set finds all Pareto-minimal pairs.

If a pair minimizing a positively weighted sum were dominated, the dominating pair would have a strictly smaller weighted sum; hence every minimizer is Pareto minimal and is found by finite enumeration. If no sufficient pair exists, report that fact. $\square$

Whether scope cost is attached to the admissible scope $S$ or to the actually replaced set $K$ is fixed as part of the optimization input. In the latter case, if $K$ is specified before observation, the candidate scopes of the theorem may be taken to be the family of $K$'s. If $K$ varies according to query answers, the worst-case cost incorporating the cost of each procedure output must be specified separately.

Note also that not every Pareto-minimal pair minimizes a positively weighted sum. For instance, the cost pairs $(0,3)$, $(2,2)$, and $(3,0)$ are all Pareto minimal, yet for the middle pair to be minimal one would need both $2\alpha\le\beta$ and $2\beta\le\alpha$ simultaneously, which is impossible for positive weights. For this reason, enumerating all Pareto-minimal solutions is distinguished from minimizing a single weighted sum.

In Part VI, we defined observation sufficiency according to the target output and separated the information required for judgment from that required for numerical correction using the same correction equation. Through local publication completion, integer congruence obstructions, and the distinction between translation corrections and overwrite replacements, we connected necessary information directly to admissible modifications. In the next part, Part VII, we investigate how to recover objects, all morphisms, and all repairs from primitive local readouts, and establish conditions under which finite information determines them completely.

---

[Previous: Chapter 20 — Observation Sufficiency and Selection](../ch20-observation-sufficiency/) ·
[Contents](../) · [Notation](../notation/) ·
[Next: Chapter 22 — Reconstruction from Local Models](../ch22-reconstruction-from-local-models/)
