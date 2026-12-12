---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 13: Fragments and Globalization — AAT Monograph"
heading: "Chapter 13: Fragments and Globalization"
eyebrow: "Part IV · Chapter 13"
abstract: "Separates local existence, compatible inverse limits, derived inverse-limit (lim¹) obstructions, and finite determination for theories covered by finite fragments, and identifies Čech, lim¹, and square-zero lifting obstructions on a single primitive example."
description: "Reconstruction from subtheory fragments, inverse-limit realizability, derived inverse limits (lim¹), comparison of Čech/lim¹/cotangent obstructions, and finite determination in AAT."
order: 115
llmsLabel: "AAT Ch. 13: Fragments and Globalization"
sourcePath: "docs/aat/algebraic_geometric_theory/part_4/chapter_13_fragments_and_globalization.md"
---

To obtain a global solution from a family of solutions on finite fragments, it is necessary not only that the choices at each stage be compatible under restriction, but also that the resulting compatible family be realizable as a global object in the original semantics. Moreover, whether a global object is uniquely determined by finitely many pieces of information is a separate question from existence. In this chapter, we cleanly separate these issues and construct, from the same primitive operations, restriction towers, reconstruction theorems, and the additional coherence obstruction appearing as the derived inverse limit $\lim^1$.

## 13.1 Fragments and Restriction Towers

We first give conditions under which objects and all morphisms of a theory are completely reconstructed as the inverse limit of restrictions over a family of subtheories (fragments) covering the theory.

**Setting 13.1 (Subtheories covering all declarations).**
Let a small theory $\mathbb T$, consisting of a signature of finite arity and Laws of finite length, be given as the union of a filtered family of subtheories $(\mathbb T_i)_{i\in I}$. That is, every declaration and every Law formula belongs to some subtheory $\mathbb T_i$, and that subtheory retains all references supporting operation domains, quantified sorts, witnesses, as well as translations and derivations. For each subtheory $\mathbb T_i$, let $\mathcal A_i$ be the category of native models of Chapter 2, and for each inclusion $\mathbb T_i\subseteq\mathbb T_j$, let $r_{ji}:\mathcal A_j\to\mathcal A_i$ be the restriction functor. Restriction retains the entire carrier of each sort as-is, and simultaneously restricts objects, all morphisms, fixation conditions, and admissibility rules. Even when fixed diagrams or admissibility conditions use infinitely many declarations, we assume all of their references are covered by this family of subtheories.

**Theorem 13.2 (Reconstruction of all objects and all morphisms).**
Under Setting 13.1, the comparison functor from the global model category to the category of strictly compatible local models and compatible local morphisms (the inverse-limit category)

**Equation (13.1)**

```math
\mathcal A_{\mathbb T}\longrightarrow\varprojlim_i\mathcal A_i
```

is an isomorphism of categories. Moreover, this isomorphism preserves designated fixed data and local admissibility rules whose references are all covered.

**Proof.**
Given a compatible family $(A_i)\in\varprojlim_i\mathcal A_i$, construct a global model $A$ as follows. For each sort $s$, choose a stage $i$ containing the declaration of $s$ and set its carrier to be $X_s(A)=X_s(A_i)$. Because the index set $I$ is filtered, any two stages $i,i'$ containing $s$ admit a common successor $j$, so the restriction equalities $r_{ji}(A_j)=A_i$ and $r_{ji'}(A_j)=A_{i'}$ ensure that this definition does not depend on the choice of stage.

For each operation, a stage containing its declaration retains the entire carriers of all input and output sorts, so the map on all inputs is uniquely extracted in the same way. Partial operations retain their designated domains and all maps on them, and the same holds for relations, quantities, and witnesses. At a stage containing the entire support of a Law, formulas are evaluated using the same full carriers, so all original Laws hold in the global model as well. Since every declaration is covered by the family of subtheories, this reconstruction of objects is unique.

For morphisms as well, the component at each sort is extracted from a stage containing it, and each structure-preservation equation is checked at a stage containing all of its references. Since composition and identities are defined componentwise, this reconstruction functor on objects and morphisms is strictly inverse to the restriction functor. Commuting equations for fixed identifications and local rules are preserved and reflected by the same method. □

This proof itself does not require the individual subtheories $\mathbb T_i$ to be finite. When the dependency closure of every declaration is finite, taking the family of all finite closed subtheories yields a reconstruction theorem from finite fragments. Moreover, when the index set $I$ admits a countable cofinal subfamily, it can be described as a countable tower, though the isomorphism of categories in Equation (13.1) holds for general filtered indices.

By contrast, for "fragments that read only value queries" rather than declaration fragments, additional conditions are needed. Fix the carrier $X_s$ of each sort, assume that every input tuple is queried in some fragment, and record a single output value for total operations and both domain membership and the output value upon membership for partial operations. If these records agree under restriction, amalgamating the values at each input reconstructs the full operations. Furthermore, if for each evaluation of every Law the finitely many required queries fit into a common later stage where they are exhaustively checked, satisfaction of Laws is also reconstructed. For morphisms, one imposes the analogous condition covering the images of all states and all inputs of preservation equations. Note that conditions such as finite support on infinite carriers do not follow from individual finite queries, so one must include records retaining such conditions—such as per-input finite-support profiles. This corresponds to the distinction between value fragments and declaration fragments in Chapter 3.

## 13.2 Realizability of Compatible Families

Even if a solution exists on every finite fragment, it is not always possible to choose infinitely many of them simultaneously so as to be compatible with restrictions. The following theorem gives two sufficient conditions: when the solution set at each stage is finite, and when a countable tower has all transition maps surjective.

**Theorem 13.3 (Global existence from nonempty finite solution sets).**
Let $S:I\to\mathrm{Set}$ be a small cofiltered diagram in which every $S_i$ is a nonempty finite set. Then the inverse limit $\varprojlim_iS_i$ is nonempty. In particular, if each $S_i$ is the set of all solutions to a primitive repair problem and satisfies Theorem 13.2 or the query-reconstruction conditions of the previous section, then an element of the inverse limit—a compatible family—reconstructs to a global solution in the original semantics. Furthermore, for a countable tower of nonempty sets in which all transition maps are surjective, the inverse limit is nonempty under the Axiom of Countable Dependent Choice.

**Proof.**
We first prove the case of a cofiltered diagram of finite sets. Equip each finite set $S_i$ with the discrete topology; under the Axiom of Choice (more precisely, compactness of products of finite discrete spaces, equivalent to the Boolean Prime Ideal Theorem), the product space $\prod_{i\in I}S_i$ is nonempty and compact. For each morphism $\alpha:j\to i$ in the diagram, the compatibility condition $x_i=S(\alpha)(x_j)$ is the equalizer of continuous maps between discrete spaces and therefore defines a closed subset of the product space.

Given any finite collection of compatibility conditions, cofilteredness of the index category provides a single cone compatible with all vertices and morphisms appearing in them. Choosing an arbitrary element in the set corresponding to the apex of that cone, mapping it to each object, and choosing the remaining coordinates arbitrarily produces a point in the product space satisfying the chosen finitely many compatibility conditions simultaneously. Hence this family of closed sets has the finite intersection property. By compactness, the intersection of all compatibility conditions is nonempty, and any element of it gives an element of $\varprojlim_iS_i$. Applying the primitive reconstruction of Theorem 13.2 to this compatible family yields a global solution in the original semantics.

Next, we prove the case of a countable surjective tower. Choose $x_0\in S_0$; at each stage $n$, surjectivity allows choosing $x_{n+1}\in S_{n+1}$ satisfying $r_{n,n+1}(x_{n+1})=x_n$. The Axiom of Countable Dependent Choice guarantees the existence of this infinite sequence. This is a sufficient condition independent of compactness of products by finiteness. □

Note that what one takes the inverse limit of here is a compatible family of "all solutions." If one extracts only the set of isomorphism classes $\pi_0$ at each stage and discards the comparison morphisms between representatives, the result is not descent data capable of reconstructing the original groupoid. At the groupoid level, one must retain objects, comparison morphisms on overlaps, and their composition coherence simultaneously, using effective descent from Chapter 10 or primitive strictification.

## 13.3 Derived Inverse Limits and Additional Obstructions

When an infinite presentation is covered by a countable ascending chain of finite closed subpresentations, even if all cohomology obstructions vanish at every finite stage, attempting to construct a global solution can encounter an additional coherence obstruction belonging to the derived inverse limit $\lim^1$.

**Construction 13.4 (Tower of complexes from primitive repairs).**
Let $K_0\subseteq K_1\subseteq\cdots$ be a countable ascending chain of closed subpresentations covering all cells. Restrict the same projection kernels, transports, and fixed parts to each $K_n$ to construct a countable tower of complexes $(D_n)$. For example, for all repairs by projection kernels we take the relative complexes $C^\bullet(K_n,P_n)$ of Chapter 11, and for linear state changes we take the two-term complex of variables and preservation equations.

Even when applying the operational constructions of Chapter 11 to a small infinite presentation, individual paths and face-rewriting sequences remain of finite length. The proofs of Equations (11.1)–(11.3) and Lemma 11.3 use only individual finite words and thus hold verbatim; defining cochain groups as the direct product of projection kernels over all cells, the mutual reconstruction with actual repairs in Theorem 11.5 also holds componentwise (on the other hand, claims from Theorem 11.7 onward that rely on finite-matrix Gaussian elimination or finite enumeration do not apply from this extension alone). The global complex $D$ is defined by the same formulas on the direct product of values over all primitive cells. Because each differential formula references only finitely many cells, the restriction maps commute with the differentials, and unique componentwise reconstruction yields $D\cong\lim D_n$.

When each degree is a direct product of projection kernels over cells and restriction is simply forgetting components, every transition map $r_{n,n+1}:D_{n+1}^q\to D_n^q$ in the tower is surjective. Zero conditions on fixed cells also preserve this surjectivity. By contrast, in degrees that impose constraints coupling multiple cells—such as degree-$0$ cochains $C_S^0$ of scoped relative complexes—surjectivity of transitions or the comparison condition noted below must be verified separately.

**Theorem 13.5 (Exact sequence of additional coherence obstructions).**
If all restriction maps in each degree in Construction 13.4 are surjective, then there is a natural quasi-isomorphism
$D\simeq R\!\lim D_n$
between the global primitive complex $D$ and the derived inverse limit $R\!\lim D_n$, and for every degree $q$ there is a short exact sequence

**Equation (13.2)**

```math
0\longrightarrow\lim\nolimits^1 H^{q-1}(D_n)
 \longrightarrow H^q(D)
 \longrightarrow\lim H^q(D_n)\longrightarrow0
```

In particular, even if the designated obstruction vanishes at every finite stage (so its image in the right-hand term is $0$), a nonzero global obstruction can remain in the left-hand term $\lim^1 H^{q-1}(D_n)$. Conversely, if the tower of cohomology groups $(H^{q-1}(D_n))$ satisfies the Mittag–Leffler condition, then this additional obstruction term vanishes.

**Proof.**
Form the product complex $P^\bullet=\prod_n D_n^\bullet$ and define the shift-difference map $\Phi:P^\bullet\to P^\bullet$ by $\Phi(x)_n=x_n-r_{n,n+1}x_{n+1}$. The standard model of the derived inverse limit $R\!\lim D_n$ is given by

**Equation (13.3)**

```math
(R\!\lim D_n)^q=P^q\oplus P^{q-1},\qquad
d(x,y)=(dx,\Phi x-dy)
```

Surjectivity of transitions in each degree implies that $\Phi$ is surjective in each degree. Indeed, for any $z=(z_n)\in P^q$, choosing $x_0$ arbitrarily and successively lifting solutions to $r_{n,n+1}x_{n+1}=x_n-z_n$ produces $x$ with $\Phi x=z$. Since the kernel of $\Phi$ is $\lim D_n$, the short exact sequence $0\to\lim D_n\to P\xrightarrow{\Phi}P\to0$ implies that embedding the kernel into Equation (13.3) via $x\mapsto(x,0)$ induces an isomorphism in all cohomology degrees (a quasi-isomorphism). Composing this with the isomorphism $D\cong\lim D_n$ of Construction 13.4 yields the desired comparison $D\simeq R\!\lim D_n$.

Because direct products of abelian groups are exact, $H^q(P)=\prod_n H^q(D_n)$. Reading $\ker(\Phi_*)=\lim$ and $\mathop{\mathrm{coker}}\nolimits(\Phi_*)=\lim^1$ in the long exact sequence in cohomology associated with the mapping cone (Equation (13.3)) yields the short exact sequence (13.2).

The Mittag–Leffler condition states that for each stage $n$, the descending chain of images from later stages $m\ge n$ eventually stabilizes. The subtower of stable images is a surjective tower, and the quotient tower has transitions into any fixed stage $n$ equal to $0$ for sufficiently large $m$. Solving $\Phi x=z$ by recursive lifting in the former and by finite sums in the latter shows that the cokernel $\lim^1$ vanishes for the original tower as well. Detailed verification of this comparison and finite sum is recorded in [Appendix C.4](../appendix-c-homological-constructions/). □

Note that even when surjectivity of transitions in each degree fails, the derived inverse limit of Equation (13.3) and the comparison map $D\to R\!\lim D_n$ from the primitive complex $D$ are still defined. Nonzero cohomology in the mapping cone of that comparison map represents an additional reconstruction issue, and identifying the middle term of the short exact sequence (13.2) with the cohomology $H^q(D)$ of the primitive problem requires proving separately that the cohomology of this mapping cone vanishes.

## 13.4 Comparison of Local Solutions, All Finite-Stage Solutions, and Global Solutions

We now verify by explicit computation that the three obstructions encountered so far—the Čech class measuring differences of local solutions on the coefficient scheme, the $\lim^1$ class arising from the tower of finite stages, and the cotangent-complex obstruction to infinitesimal lifting along a square-zero extension—correspond under natural comparison maps to the exact same nonzero obstruction class for a single concrete primitive input.

**Example 13.6 (Classification of changes from all operations).**
Use the protocol of [Example 7.11](../ch07-semantic-changes-and-composition/). Over a coefficient ring $R$, take state carrier $X_n=R$ at each stage $n\ge0$, fixed external parameter $R$, all translations $T_{n,u}(x)=x+u$, transition operations $d_n^a(x)=2x+a_n$, and a constant observation. The Laws are the additive action laws and covariance $d_n^aT_{n+1,u}=T_{n,2u}d_n^a$.

Any semantics-preserving morphism $h=(h_n)$ from model $A^0$ to $A^a$ preserves all translations and therefore must be of the form $h_n(x)=x+c_n$, leaving as the commutation condition with $d_n$ precisely

**Equation (13.4)**

```math
c_n-2c_{n+1}=a_n
```

Conversely, every solution $(c_n)$ of Equation (13.4) defines a semantics-preserving morphism preserving all operations and observations. Sending a fixed sequence $a\in R^{\mathbb N}$ into each $R$-algebra, the same evaluation on generic elements holds for coefficient families natural in all $R$-algebras, so the solution functor is represented by the affine scheme

```math
Y_a=\mathop{\mathrm{Spec}}\nolimits R[c_0,c_1,\ldots]/(c_n-2c_{n+1}-a_n)
```

The $n$-th finite stage is the affine line with the trailing variable $c_n$ free, and the transition from stage $n+1$ to stage $n$ is given by $c_n=2c_{n+1}+a_n$.

**Proposition 13.7 (Three presentations of the same designated class).**
In Example 13.6, take $R=\mathbb Z$ and the alternating sequence $a_{2j}=1,a_{2j+1}=0$ ($j\ge0$). Then an integer solution exists at every finite stage, and global solutions across all stages exist over each open set of the open covering $D(2),D(3)\subseteq\mathop{\mathrm{Spec}}\nolimits\mathbb Z$, yet no global solution exists over $\mathbb Z$. This nonexistence of a global solution corresponds to the exact same nonzero obstruction class in the three presentations below: the Čech class, the $\lim^1$ class, and the obstruction to actual square-zero lifting.

**Proof: Finite stages and coefficient localization.**
At each finite stage $n$, setting $c_n=0$ and solving Equation (13.4) backwards via $c_k=2c_{k+1}+a_k$ yields an integer solution. On the other hand, if a global integer solution $(c_n)_{n\ge0}$ existed, iterating Equation (13.4) two steps at a time gives
$c_{2j}-4c_{2j+2}=1$, i.e., $3c_{2j}+1=4(3c_{2j+2}+1)$,
so $3c_0+1=4^m(3c_{2m}+1)$ holds for all $m\ge0$. Since the integer $3c_0+1$ is divisible by $4^m$ for all $m$, we must have $3c_0+1=0$, contradicting $c_0\in\mathbb Z$.

In contrast, over the coefficient localization $U=D(2)=\mathop{\mathrm{Spec}}\nolimits\mathbb Z[1/2]$, starting from $c_0=0$ one solves recursively forward via $c_{n+1}=(c_n-a_n)/2$. Over $V=D(3)=\mathop{\mathrm{Spec}}\nolimits\mathbb Z[1/3]$, the sequence $c_{2j}=-1/3,c_{2j+1}=-2/3$ satisfies Equation (13.4) at all stages. Since $(2,3)=\mathbb Z$, the two open sets $U,V$ cover $\mathop{\mathrm{Spec}}\nolimits\mathbb Z$.

**Proof: Čech class.**
Let $G(R)=\{g\in R^{\mathbb N}:g_n=2g_{n+1}\}$ be the sheaf of solutions to the homogeneous equation $g_n=2g_{n+1}$. Being the kernel of a map between countable products of the structure sheaf, $G$ is a sheaf. Taking differences of two solutions makes $Y_a$ locally isomorphic to $G$ over the open covering $\{U,V\}$, so $Y_a$ is an actual $G$-torsor. Identifying solutions by their initial term $g_0$ gives
$G(U)=\mathbb Z[1/2]$, $G(V)=0$, and $G(U\cap V)=\mathbb Z[1/6]$
(the second equality follows from $\bigcap_{n\ge0}2^n\mathbb Z[1/3]=0$). Since the initial term of the difference $c^V-c^U$ of the two local solutions is $-1/3-0=-1/3$, the Čech cohomology class is

**Equation (13.5)**

```math
[c^V-c^U]=[-1/3]\in
\check H^1(\{U,V\},G)=\mathbb Z[1/6]/\mathbb Z[1/2]
```

which is a nonzero class of order $3$.

**Proof: Tower of complexes and designated $\lim^1$ class.**
Let the $n$-th finite-stage homogeneous complex be $D_n=[\mathbb Z^{n+1}\xrightarrow d\mathbb Z^n]$ (in degrees $0,1$) with $d(c)_i=c_i-2c_{i+1}$. The transition maps in each degree are component projections and hence surjective. The cohomology at each stage is $H^1(D_n)=0$ and $H^0(D_n)\cong\mathbb Z$ identified via the trailing component $c_n$, with the induced transition map from stage $n+1$ to stage $n$ being multiplication by $2$ ($\times 2$). The global primitive change complex is

```math
D=\left[\prod_{n\ge0}\mathbb Z\xrightarrow d\prod_{n\ge0}\mathbb Z\right],
\qquad H^1(D)\cong\lim\nolimits^1(\mathbb Z,\times2)
```

By the short exact sequence (13.2) of Theorem 13.5, the designated class $[a]\in H^1(D)$, which vanishes at every finite stage, lies in the left-hand term $\lim^1(\mathbb Z,\times2)$. This cokernel is computed via the explicit isomorphism using the ring of $2$-adic integers $\mathbb Z_2$:

**Equation (13.6)**

```math
\mathop{\mathrm{coker}}\nolimits d\longrightarrow\mathbb Z_2/\mathbb Z,\qquad
[a]\longmapsto\left[\sum_{n\ge0}2^na_n\right]
```

Indeed, the series on the right converges in the $2$-adic topology, and for $a=d(c)$ the sum telescopes to $c_0\in\mathbb Z$. Conversely, if the sum equals an integer $m$, then $c_n=(m-\sum_{i<n}2^ia_i)/2^n$ are all integers satisfying $d(c)=a$. Surjectivity follows immediately from the binary expansion of any $2$-adic integer. For our alternating sequence $a$, the sum is $1+4+4^2+\cdots=-1/3\in\mathbb Z_2$.

To compare this with the Čech class of Equation (13.5), construct an injective homomorphism $\mathbb Z[1/6]/\mathbb Z[1/2]\hookrightarrow\mathbb Z_2/\mathbb Z$ as follows. For any $x\in\mathbb Z[1/6]$, choose $b\in\mathbb Z[1/2]$ such that $x-b\in\mathbb Z_2$, and send $[x]\mapsto[x-b]\in\mathbb Z_2/\mathbb Z$ (if $x=n/(2^r3^s)$, choose an integer $m$ with $n-m3^s\equiv0\pmod{2^r}$ and set $b=m/2^r$). The difference between two choices lies in $\mathbb Z[1/2]\cap\mathbb Z_2=\mathbb Z$, and shifting the representative of $x$ by an element of $\mathbb Z[1/2]$ also vanishes in the quotient $\mathbb Z_2/\mathbb Z$, so this map is well-defined. If the image is $0$, then $x-b\in\mathbb Z$, whence $x\in\mathbb Z[1/2]$, proving injectivity. In particular, the class $[-1/3]$ of Equation (13.5) is sent directly by this injection to the homonymous class $[-1/3]\in\mathbb Z_2/\mathbb Z$ of Equation (13.6).

This agreement is not a numerical coincidence. Taking the direct product of the short exact sequences of coefficients in each degree—using the difference map $r_V-r_U$ here—yields a short exact sequence of complexes

```math
0\to D(\mathbb Z)\to D(\mathbb Z[1/2])\oplus D(\mathbb Z[1/3])
 \to D(\mathbb Z[1/6])\to0
```

A lift of the local difference $c^V-c^U$ is $(c^U,c^V)$, whose differential is $(a,a)$, so the connecting homomorphism sends the Čech class $[c^V-c^U]$ directly to $[a]\in H^1(D(\mathbb Z))$. Note that under the convention of Chapter 11 using the difference $r_U-r_V$ and the correction equation $dh=-\delta$, attaching a minus sign to the lift gives $\partial[z]=[\delta]$, using the exact same connecting construction including signs.

**Proof: Primitive extension and infinitesimal lifting.**
From the constants $a_n$ of the primitive adapter, construct the extension of abelian groups

```math
E_a=(\mathbb Z z\oplus\bigoplus_{n\ge0}\mathbb Z e_n)/(e_n-2e_{n+1}-a_nz)
```

From the injective transitions of the finite stages $\mathbb Zz\oplus\mathbb Ze_n$, we obtain a short exact sequence $0\to\mathbb Zz\to E_a\to\mathbb Z[1/2]\to0$. Retractions $z\mapsto1,e_n\mapsto c_n$ correspond bijectively to solutions of Equation (13.4). Computing this extension via the free resolution $e_n\mapsto e_n-2e_{n+1}$ of $\mathbb Z[1/2]$ yields the same class $[a]\in\mathop{\mathrm{Ext}}\nolimits^1_{\mathbb Z}(\mathbb Z[1/2],\mathbb Z)$.

Furthermore, distinguishing the fixed integer sequence $a$ from universal parameters, set

```math
S=\mathbb Z[y_0,y_1,\ldots],\quad P=S[c_0,c_1,\ldots],\quad
f_n=y_n-c_n+2c_{n+1},\quad A=P/(f_n:n\ge0)
```

Then $A\cong\mathbb Z[c_0,c_1,\ldots]$, and the map from the base ring is $S\to A,\ y_n\mapsto c_n-2c_{n+1}$. Evaluation and extraction of the actual operations in Example 13.6 directly show that this represents the universal change family over all $S$-algebras. Now specify $S\to R',\ y_n\mapsto\epsilon a_n$ on the square-zero extension $R'=\mathbb Z[\epsilon]/(\epsilon^2)\to R=\mathbb Z$, and take the reduced point $x:A\to R,\ c_n\mapsto0$. Applying Theorem 12.2 with base ring $k=S$, this reduced point lies on the fiber over $y=0$. Every lift has the form $c'_n=\epsilon x_n$, and preservation of the actual operations is equivalent to $d(x)=a$. For the ambient lift $\widetilde c=0$, the residual is $r([f_n])=\epsilon a_n$ and the correction differential is $-d$, so under the conventions of Theorem 12.2 as well, the designated obstruction is the same class $[a]\in\mathop{\mathrm{coker}}\nolimits d$.

In this example, the full cotangent complex $L_{A/S}$ can also be computed explicitly. Changing variables via $t_n=f_n$ gives $P\cong\mathbb Z[c_n,t_n:n\ge0]$ and $I=(t_n)$, so extracting the linear coefficients of $t_n$ yields $I/I^2=\bigoplus_{n\ge0}A[f_n]$. Moreover, since both $S$ and $A$ are polynomial rings over $\mathbb Z$, the cotangent complex of polynomial rings in Appendix C.1 and the transitivity triangle for $\mathbb Z\to S\to A$ express $L_{A/S}$ as the mapping cone of the map $dy_n\mapsto dc_n-2dc_{n+1}$. Hence all cohomology in degrees $\le -2$ vanishes, and low-degree comparison yields
$L_{A/S}\simeq\bigl[\bigoplus_{n\ge0}A[f_n]\to\bigoplus_{n\ge0}A\,dc_n\bigr]$ ($[f_n]\mapsto -dc_n+2dc_{n+1}$).

The derived pullback $\mathbb Z\otimes_A^{\mathbf L}L_{A/S}$ along the zero point $x:A\to\mathbb Z$ is computed, since both terms are free modules, by the complex
$K=\bigl[\bigoplus_{n\ge0}\mathbb Z\xrightarrow{-b}\bigoplus_{n\ge0}\mathbb Z\bigr]$ (in degrees $-1,0$, with $b(e_n)=e_n-2e_{n+1}$).
Using the standard differential $d_{\mathrm{Hom}}u=d_Mu-(-1)^{|u|}ud_K$ of derived $\mathrm{Hom}$,
$R\mathop{\mathrm{Hom}}\nolimits_A(L_{A/S},\mathbb Z)\simeq R\mathop{\mathrm{Hom}}\nolimits_{\mathbb Z}(K,\mathbb Z)$
coincides with the product complex $D$ above, and the residual cocycle is $a$ itself. The map $b$ is injective on finite support with cokernel $\mathbb Z[1/2]$. Identifying the cokernel via $dc_n\mapsto -2^{-n}$, a chain isomorphism to the free resolution computing the extension $E_a$ above is given by $[f_n]\mapsto e_n$ in degree $-1$ and $dc_n\mapsto -e_n$ in degree $0$. Thus it sends the residual sequence $a$ unchanged to the cocycle of $E_a$, yielding the exact same designated class in $\mathop{\mathrm{Ext}}\nolimits^1_{\mathbb Z}(\mathbb Z[1/2],\mathbb Z)$. At each finite stage one can freely lift the trailing variable to construct a solution, yet no global lift exists. □

## 13.5 Stability and Conditions for Finite Determination

Finally, we illustrate that the vanishing of the additional obstruction $\lim^1$ is distinct from unique determination of global solutions at a finite stage (finite determination), and state a sufficient condition via stabilization.

**Example 13.8 (Vanishing of the additional obstruction versus finite determination).**
Consider the countable tower $D_n=\mathbb Z^n$ concentrated in degree $0$, with transition maps projecting out the trailing component. Because all transitions are surjective, $\lim^1 D_n=0$, and the space of global solutions is $\lim D_n=\mathbb Z^{\mathbb N}$. However, for any finite stage $N$, there always exist two global sequences that agree identically through stage $N$ yet differ thereafter. Hence the vanishing of the additional obstruction $\lim^1$ does not imply determination of global solutions at any finite stage.

**Proposition 13.9 (Finite determination in a stabilized tower).**
In a countable tower of solution sets $(S_n,r_{n,n+1})$, if all transition maps $r_{n,n+1}$ for $n\ge N$ beyond some stage $N$ are bijections, then the restriction map $\lim S_n\to S_N$ is a bijection. Moreover, when primitive reconstruction holds, a solution at stage $N$ determines a unique global solution.

**Proof.**
Given a solution $x_N\in S_N$ at stage $N$, the components for $n>N$ are uniquely determined recursively by the inverses of the bijective transitions, and the components for $n<N$ are uniquely determined by the restriction maps. This provides a two-sided inverse to the restriction map $\lim S_n\to S_N$, and its composite with the primitive reconstruction of Theorem 13.2 is also unique. □

**Problem 13.10 (Relative reconstruction and checking rules).**
[Chapter 22](../ch22-reconstruction-from-local-models/) constructs reconstruction from totality, Law, and support conditions on primitive tables in Theorem 22.2, and comparison of families of all constrained solutions in Theorem 22.5. [Chapter 23](../ch23-finite-determination/) constructs finite determination of operational graphs in Theorem 23.1 and algorithms for finite inputs in Theorem 23.2. Using these conditions, find conditions for more general outputs to be determined via finite fragments. Distinguish determination of the entire object, determination of specific observation values, determination of the existence of a repair, and construction of a single repair, verifying stable images, finite presentations, totality, supports, and checking rules from primitive inputs. Furthermore, for general small cofiltered indices that lack a countable cofinal tower, compare derived inverse limits involving higher $R^p\!\lim$ with actual repair problems. Finally, for restrictions lacking degreewise surjectivity, compute the mapping cone of the comparison map in Construction 13.4 and identify additional conditions for compatible families to be effective in the primitive semantics.

[Previous Chapter](../ch12-deformations-and-obstructions/) · [Table of Contents](../) · [Notation](../notation/)
