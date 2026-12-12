---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 12: Deformations, Singularities, and Repair Obstructions — AAT Monograph"
heading: "Chapter 12: Deformations, Singularities, and Repair Obstructions"
eyebrow: "Part IV · Chapter 12"
abstract: "Formulates deformation and obstruction theory for AAT repairs: lifting along square-zero extensions via primitive residuals and the cotangent complex, Jacobian smoothness criteria, Čech gluing obstructions and SAGA semantic comparison, derived intersections and Tor, interaction supports, Law-generated conormal coefficients, triple obstructions with indeterminacy, non-abelian overlap coherence, and standard smooth charts for realizing specified requirements."
description: "AAT deformation theory: cotangent complex lifting obstructions, Jacobian smoothness, SAGA comparison, derived intersections, triple obstructions, and non-abelian descent."
order: 114
llmsLabel: "AAT Ch. 12: Deformations and Obstructions"
sourcePath: "docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md"
---

To specify repair obstructions rigorously, one must first state clearly which objects are being deformed and which data are held fixed. Obstructions to solving equations locally, obstructions to gluing local solutions together, and higher-order additional structures arising from the intersection of multiple Laws are all constructed from the same primitive Laws, yet they inhabit different degrees and carry different coefficients. In this chapter we formulate lifting along square-zero extensions, smoothness criteria via the Jacobian matrix, Čech cohomology and semantic comparison via SAGA, Tor of derived intersections, supports of change interactions, and first-order lifting of designated sections with Law-generated conormal coefficients. We further construct triple obstruction sets with choice indeterminacy, non-abelian overlap corrections, and relative lifting that realizes specified requirements.

## 12.1 Objects of Deformation and Fixed Data

We first establish the general algebraic lifting problem and its relationship to the deformed objects and fixed data represented on semantic charts.

**Setup 12.1 (Relative deformation problem).**
As a purely algebraic setting, take a base commutative ring $k$, a small set of variables $\Lambda$, the polynomial ring $P=k[x_\lambda\mid\lambda\in\Lambda]$, an arbitrary ideal $I\subseteq P$, and the quotient ring $A=P/I$. Here each polynomial in $P$ involves only finitely many variables.

When applying this to semantic deformation problems, we use families with finitely many sorts, finitely many total polynomial operations, a finite degree bound, and finite free carriers, interpreting operations and Laws as natural maps over all coefficient algebras. For explicit chart constructions, we use the finite diagrams, translations, polynomial equations, and unit conditions of [Theorem 6.5](../ch06-families-and-moduli/) for realization families, [Proposition 7.9](../ch07-semantic-changes-and-composition/) for families of all changes, and [Definition 8.5 and Theorem 8.6](../ch08-constrained-changes-and-completions/) for constrained change families. In constrained fibers we retain the fixed identifications of Corollary 8.9; evaluations are polynomial maps in the coefficients, and evaluation conditions $V$ are given by finitely many polynomial equations and unit conditions.

On these based charts, coefficient rings represent semantic records as follows:

- Among the endpoints of changes, trivializations of fixed parts, observations, admissibility rules $H$, and evaluation conditions $V$, we specify which items are held fixed, together with their lifts after change of coefficients. The base ring $k$ is taken to contain the coefficients representing these fixed data.
- On a marked affine chart, we also specify coordinates for the basis and fixed identifications, denoting the remaining variable coordinates by $x_1,\ldots,x_n$.
- On this finite semantic chart, from the residuals obtained by evaluating primitive Laws, operation-preservation equations, and fixed conditions on generic elements, we construct the ambient polynomial ring $P=k[x_1,\ldots,x_n]$, the residual ideal $I=(f_1,\ldots,f_m)$, and the coordinate ring $A=P/I$. Unit conditions are expressed by adjoining an inverse variable and the relation that their product equals $1$.

Next, a **square-zero extension**
$0\to M\to R'\xrightarrow\pi R\to0$
is a surjective homomorphism $\pi$ of $k$-algebras whose kernel $M$ satisfies $M^2=0$. A **scheme-point lift** of a reduced point $x:A\to R$ is a $k$-algebra morphism $x':A\to R'$ satisfying $\pi x'=x$; the totality of such lifts forms a set. By contrast, a lift of a realization forgetting the choice of basis consists of an object $X'$ over $R'$ together with a reduction isomorphism $X'\otimes_{R'}R\cong X$, forming a groupoid whose morphisms are all comparison morphisms preserving the reduction isomorphism. In the sections below, we keep these two lifting problems clearly distinguished.

## 12.2 Local Lifting, Primitive Residuals, and the Cotangent Complex

In this section we construct the obstruction to lifting scheme points along square-zero extensions using primitive residuals and the cotangent complex $L_{A/k}$.

**Theorem 12.2 (Local lifting and designated obstruction).**
For any quotient ring $A=P/I$ and reduced point $x:A\to R$ in Setup 12.1, one can construct from primitive residuals a designated obstruction class independent of the choice of ambient lift:

**Equation (12.1)**

```math
\mathrm{ob}(x,R')\in
\mathop{\mathrm{Ext}}\nolimits^1_A(L_{A/k},M)
=\frac{\mathop{\mathrm{Hom}}\nolimits_A(I/I^2,M)}
 {\mathop{\mathrm{im}}\nolimits(\mathop{\mathrm{Hom}}\nolimits_A(\Omega_{P/k}\otimes_PA,M))},
```

where $A$ acts on $M$ via the reduced point $x$. Vanishing of this obstruction class is equivalent to the existence of a scheme-point lift $x':A\to R'$ satisfying the Laws, and when nonempty, the set of all lifts is a torsor under $\mathop{\mathrm{Der}}\nolimits_k(A,M)$. Moreover, on the finite semantic charts of Setup 12.1, this correspondence naturally identifies with semantic lifts preserving the fixed data including bases and identifications.

**Construction and proof.**
First, for each variable $x_\lambda$, choose an arbitrary lift to $R'$ of the image $x(\overline{x_\lambda})\in R$ of its residue class $\overline{x_\lambda}\in A$, defining a $k$-algebra morphism $\widetilde x:P\to R'$ (an ambient lift). For any $f\in I$, $\pi(\widetilde x(f))=x(\overline f)=0$ implies $\widetilde x(f)\in M$, and since $M^2=0$, $I^2$ is sent to $0$. This induces a residual map $r:I/I^2\to M$. Moreover, for any $g\in P$ and $f\in I$, $\widetilde x(gf)=x(\overline g)r(f)$, so $r$ is $A$-linear.

Next, if we modify the lifts of the variables by $u=(u_\lambda)\in\prod_{\lambda\in\Lambda}M$, setting $\widetilde x'(x_\lambda)=\widetilde x(x_\lambda)+u_\lambda$, then $M^2=0$ kills all terms of degree $\ge 2$, and the residual changes to

**Equation (12.2)**

```math
r'(f)=r(f)+\sum_{\lambda\in\Lambda}\frac{\partial f}{\partial x_\lambda}(x)u_\lambda.
```

Since each polynomial $f$ involves only finitely many variables, this sum is finite. Because $\Omega_{P/k}\otimes_PA=\bigoplus_{\lambda\in\Lambda}A\,dx_\lambda$, the difference above is the composition of an $A$-linear map $\Omega_{P/k}\otimes_PA\to M$ with the canonical differential $d:I/I^2\to\Omega_{P/k}\otimes_PA$. Hence the class $\mathrm{ob}(x,R')=[r]$ in the quotient module of Equation (12.1) is independent of the choice of ambient lift.

If this class is $0$, we can choose a correction $u$ satisfying $r+du=0$; the resulting corrected ring morphism $\widetilde x':P\to R'$ annihilates $I$ and therefore factors through $A=P/I$ to give a lift $x':A\to R'$. Conversely, if a lift $x'$ exists, choosing it as the ambient lift gives $r=0$. Furthermore, for any two lifts $x'_1,x'_2:A\to R'$, their difference $D(a)=x'_2(a)-x'_1(a)$ satisfies the Leibniz rule $D(ab)=x(a)D(b)+x(b)D(a)$ by $M^2=0$, hence is a $k$-derivation; conversely, adding any $k$-derivation to a lift yields another ring morphism, so the set of lifts is a $\mathop{\mathrm{Der}}\nolimits_k(A,M)$-torsor.

The relation module $I/I^2$ is constructed by mapping the free module $\bigoplus_{j\in J}P\to I$ for any generating family $(f_j)_{j\in J}$, taking all syzygies $\sum g_jf_j=0$ as the kernel, and quotienting further by $I^2$. Constructing the required free resolution as in [Appendix C.1](../appendix-c-homological-constructions/), the canonical truncation $\tau_{\ge-1}L_{A/k}$ of the cotangent complex is represented by the two-term complex $[I/I^2\to\Omega_{P/k}\otimes_PA]$, whose first cohomology of derived $\mathrm{Hom}$ is precisely Equation (12.1). When changing the presentation $P\twoheadrightarrow A$ to another presentation, we form the combined presentation and use the comparison morphism eliminating the added variables and their defining equations. Since primitive residuals measure the failure to lift the same ring morphism, presentation comparison maps the designated obstruction class to the corresponding one.

Finally, we show agreement with semantic lifts on the finite semantic charts of Setup 12.1. While a point of the chart evaluates primitive operations, quantities, state morphisms, and fixed identifications, Lemma 8.4 recovers all operation coefficients from evaluation on generic elements, and recovers state matrices, fixed identifications, and their inverses from images of the standard basis. That these evaluation and extraction maps are mutually inverse is the presentation correspondence of Theorem 6.5, Proposition 7.9, and Theorem 8.6. Because reduction commutes with this correspondence by naturality in ring morphisms, every semantic lift yields lifts of all variables. Vanishing of all coefficients of Laws and preservation equations is equivalent to semantic identities over all algebras, and preserving fixed data agrees with preserving the image of the base ring $k$. Hence the set of scheme-point lifts and the set of semantic lifts mutually recover each other. □

The following simple example illustrates higher-order lifting obstructions indistinguishable by tangent-space dimension alone, as well as the role of syzygies among redundant generators.

**Example 12.3 (Squares, cubes, and redundant residuals).**
Take $R=k[\epsilon]/(\epsilon^2)$, $R'=k[\epsilon]/(\epsilon^3)$, and the reduced point $x(t)=\epsilon$. Every ambient lift has the form $t\mapsto\epsilon+c\epsilon^2$ ($c\in k$). For the Law $t^2=0$, the residual is $(\epsilon+c\epsilon^2)^2=\epsilon^2$, which is nonzero regardless of the correction $c$, so no lift exists. By contrast, for the Law $t^3=0$, the residual is $0$ for every lift. Although both schemes have a $1$-dimensional tangent space at the origin, this lifting problem clearly distinguishes them. Moreover, even if one writes the ideal redundantly as $(t^2,t^3)$, the ideal itself is still $(t^2)$, and the relation $t\,[t^2]-[t^3]=0$ in the relation module links the two residuals; counting them as two independent obstructions is therefore erroneous.

## 12.3 Tangent Spaces, Smooth Points, and Singularities

In this section we characterize the space of first-order deformations and smoothness on finite-type semantic charts via the Jacobian matrix.

**Theorem 12.4 (First-order semantic deformations and the Jacobian matrix).**
For a finite-type chart representing semantics in Setup 12.1, take a rational point $x$ over a perfect field $k$. Assume that in a neighborhood of $x$, the ideal $I$ is generated by a regular sequence $f_1,\ldots,f_r$ of length $r$, with $n$ ambient variables. Then first-order semantic deformations preserving the fixed data (including bases and fixed identifications) are in natural bijection with the kernel $\ker J_x$ of the Jacobian matrix $J_x=(\partial f_i/\partial x_j)(x)$. Moreover, the chart is smooth at $x$ if and only if $\mathop{\mathrm{rank}}\nolimits J_x=r$.

**Proof.**
Writing a lift to the ring of dual numbers $k[\epsilon]/(\epsilon^2)$ as $x_j+\epsilon u_j$, the expansion of the Law polynomials is
$f_i(x+\epsilon u)=f_i(x)+\epsilon\sum_{j=1}^n J_{ij}u_j$.
Since $f_i(x)=0$ at $x$, all lifts correspond precisely to the solution space $\ker J_x$ of the linear system $J_xu=0$. The correspondence between evaluation into semantic data and coefficient extraction from generic elements is the same as in Theorem 12.2.

The local ring cut out by the regular sequence $f_1,\ldots,f_r$ has dimension $n-r$, while the tangent space has dimension $\dim_k\ker J_x=n-\mathop{\mathrm{rank}}\nolimits J_x$. By the local criterion of [Lemma C.2](../appendix-c-homological-constructions/), at a rational point over a perfect field, equality of these two dimensions (i.e., $\mathop{\mathrm{rank}}\nolimits J_x=r$) is equivalent to smoothness.

Note that when redundant Laws are added, the increased count must not be confused with the length $r$ of a regular sequence. For instance, if $g=\sum a_if_i$, then at $x$ its differential is $dg=\sum a_i(x)df_i$, which is absorbed into the original row space. Conversely, choosing another generating family of the same ideal leaves the row space of the Jacobian matrix invariant, since each $f_i$ is a linear combination of the new generators. Because the relation module $I/I^2$ and its differential are likewise unchanged, the tangent space and the comparison in Equation (12.1) are independent of the generating presentation of the ideal. □

In Example 12.3, the origins of $t^2=0$ and $t^3=0$ are both singular points, since their local rings have dimension $0$ while their tangent spaces have dimension $1$. On the other hand, for $xy=0$, at the point $(1,0)$ the Jacobian matrix is $(0,1)$ of rank $1$, which is smooth, whereas at the origin $(0,0)$ it has rank $0$ and is singular. This is the geometric manifestation of the fact that while both change directions are free to first order, the product Law $xy=0$ constrains them at second order.

## 12.4 Gluing Local Lifts and Semantic Comparison

Even when local lifts exist on each member of a cover, they need not glue to a global lift. We first formulate the Čech $1$-cocycle defined by differences of local lifts, and then establish the SAGA theorem comparing the relation quotient of repair words with the residual quotient of equations, the secondary obstruction for groupoids, and the comparison with the affine operations of Chapter 11.

**Theorem 12.5 (Differences of local lifts).**
Take a finite ordered inclusion cover $\mathcal U=(U_i\subseteq W)$ together with all its intersections. Let $\mathscr P$ be a presheaf of actual lifts and $M$ a presheaf of abelian groups such that the action of $M$ on $\mathscr P$ commutes with restriction. Assume that $\mathscr P$ is a nonempty $M$-torsor on each cover member and every nonempty intersection, and that the map from $\mathscr P(W)$ to the set of strict matching families on $\mathcal U$ is bijective (on empty intersections, take $M=0$ and $\mathscr P$ to be a single point).

Choosing a local lift $p_i\in\mathscr P(U_i)$ on each cover member and writing $p_j=p_i+r_{ij}$ on double intersections, we have $r_{ij}+r_{jk}=r_{ik}$, defining a designated class $[r]\in\check H^1(\mathcal U,M)$. This class vanishes if and only if a global lift in $\mathscr P(W)$ exists.

**Proof.**
By the free and transitive action of $M$, the differences $r_{ij}$ on double intersections are uniquely determined, and since the action commutes with restriction, forming differences commutes with restriction. Restricting to triple intersections and summing the three differences yields the cocycle condition $r_{ij}+r_{jk}=r_{ik}$. Changing the local lifts from $p_i$ to $p_i+a_i$ changes the differences to $r_{ij}+a_j-a_i$, so the cohomology class $[r]\in\check H^1(\mathcal U,M)$ is independent of choices. If the class is $0$, we can correct by an appropriate $0$-cochain $a_i$ so that all differences on double intersections vanish, and the strict matching condition for the specified cover glues them to a global lift. Conversely, if a global lift exists, the differences between its restrictions and $p_i$ give a $0$-cochain killing the original $1$-cocycle. □

Next we formulate **SAGA** (the comparison between semantic coefficients constructed from relations on repair words and equational quotient coefficients constructed from equations in an observation ring). For the cover $\mathcal U$ of Theorem 12.5, write $\mathcal U_\cap$ for the diagram consisting of the cover members, all their intersections, and the inclusion morphisms. On this diagram, we construct two structures independently of each other:

- **Semantic side**: A set $S(U)$ of supported Atoms with restriction maps, together with a subgroup $R_{\mathrm{rep}}(U)$ of repair relations inside the free abelian group $F(U)=\mathbb Z[S(U)]$ preserved by restriction, forming the quotient group $M_{\mathrm{sem}}=F/R_{\mathrm{rep}}$.
- **Equational side**: A presheaf of commutative rings $O_E$, indices $i$ of required equations, underlying Atoms $a$, symbolic violation coordinates $\nu_{i,a}$ commuting with restriction, and residuals $\epsilon_{A,i,a}$ for each realization reading $A$. We assume that residuals satisfy $\epsilon_{A,i,a}|_{U'}=\epsilon_{A|_{U'},i|_{U'},a|_{U'}}$ under restriction of readings, equation indices, and Atoms. From these we form the ideal and quotient ring

  ```math
  I_{\mathrm{Ob}}^E(U)=(\nu_{i,a}:i\text{ is required}),\qquad
  Q_E(U)=O_E(U)/I_{\mathrm{Ob}}^E(U).
  ```

The generators and relations of the former come from actual operations, while the ideal of the latter comes from equational coordinates.

Associating to each supported Atom $\lambda\in S(U)$ an underlying Atom $\pi(\lambda)$, a required equation index $i_\lambda$, and a reading $A_\lambda$ commuting with restriction, we define the starting point of the comparison map by
$\chi(\lambda)=[\epsilon_{A_\lambda,i_\lambda,\pi(\lambda)}]\in Q_E(U)$,
and write $\widetilde\chi:F\to Q_E$ for its extension to the free abelian group.

**Theorem 12.6 (SAGA: comparison of generated quotients, repair words, and designated classes).**
For the input above, assume the following:

1. The presheaf of free abelian groups $F$ acts as a group on the presheaf of actual states $P_{\mathrm{sem}}$ (satisfying identity, sum, and inverse action laws and $(wp)|_{U'}=(w|_{U'})(p|_{U'})$), the relation subgroup $R_{\mathrm{rep}}$ acts trivially, and words act transitively on nonempty local states over every cover member and intersection.
2. The group action of $Q_E$ on the independent presheaf of equational lifts $P_E$ also commutes with restriction, and makes $P_E$ a $Q_E$-torsor whenever nonempty over every cover member and intersection.
3. A map $\beta:P_{\mathrm{sem}}\to P_E$ commuting with restriction satisfies $\beta(\lambda p)=\chi(\lambda)+\beta(p)$ for every generator $\lambda$.
4. On each cover member $U_i$, an actual local state $p_i\in P_{\mathrm{sem}}(U_i)$ and an equational local lift $e_i\in P_E(U_i)$ are specified (these and their restrictions ensure that both states exist on every cover member and every nonempty intersection).
5. On every cover member and every nonempty intersection, the following two completeness conditions hold:

   ```math
   \ker\widetilde\chi\subseteq R_{\mathrm{rep}},\qquad
   \mathop{\mathrm{im}}\nolimits\widetilde\chi=Q_E.
   ```

6. On empty intersections, both coefficients are $0$ and both state sets are singletons.

Then a natural isomorphism $\Phi:M_{\mathrm{sem}}\xrightarrow{\sim}Q_E$ is generated on the diagram $\mathcal U_\cap$, sending the Čech designated classes formed from differences of local states on the two sides to one another. Moreover, if $P_{\mathrm{sem}}(W)$ is in bijection with the set of strict matching families on the specified cover, then vanishing of this designated class is equivalent to the existence of a global actual state.

**Proof.**
First, extending equivariance on generators $\beta(\lambda p)=\chi(\lambda)+\beta(p)$ to sums and inverses yields $\beta(wp)=\widetilde\chi(w)+\beta(p)$ for every word $w\in F$. Taking a state $p$ on a cover member or nonempty intersection by restricting a specified $p_i$, and acting by any $w\in R_{\mathrm{rep}}$, triviality of the $R_{\mathrm{rep}}$-action gives
$\beta(p)=\beta(wp)=\widetilde\chi(w)+\beta(p)$.
Since the $Q_E$-action on $P_E$ is free, $\widetilde\chi(w)=0$, so $R_{\mathrm{rep}}\subseteq\ker\widetilde\chi$. Combining this with the two completeness conditions yields $\ker\widetilde\chi=R_{\mathrm{rep}}$ and surjectivity of $\widetilde\chi$, so the universal property of quotients induces an isomorphism $\Phi:M_{\mathrm{sem}}\xrightarrow{\sim}Q_E$. Since commutation with restriction holds on generators, it descends to the quotient, giving a natural isomorphism on the diagram $\mathcal U_\cap$.

Moreover, if a word $w\in F$ fixes a state $p$, the same calculation gives $w\in\ker\widetilde\chi$, and hence $w\in R_{\mathrm{rep}}$ by the first completeness condition. Together with transitivity of the action, this makes $P_{\mathrm{sem}}$ an $M_{\mathrm{sem}}$-torsor.

Next we compare the specified actual local states $p_i$ with the equational local lifts $e_i$. Since $P_E(U_i)$ is a $Q_E(U_i)$-torsor, there exists a unique $a_i\in Q_E(U_i)$ with $e_i=\beta(p_i)+a_i$. Comparing the difference cocycles on double intersections yields $r_E=\Phi(r_{\mathrm{sem}})+\check d a$. Applying $\Phi$ on all intersections gives an isomorphism of Čech complexes, so the designated classes on the two sides agree completely under $\Phi$. The final conclusion follows by applying Theorem 12.5 to $P_{\mathrm{sem}}$. Note that the natural isomorphism of coefficients is asserted only on the diagram $\mathcal U_\cap$; it does not claim an extension to regions where local states or the two completeness conditions have not been verified. □

### A family proving the two completeness conditions and the sheaf condition from primitive cyclic operations

We construct a concrete family in which all hypotheses of Theorem 12.6 (including the two completeness conditions and the sheaf condition for actual states) are verified purely from primitive cyclic operations without relying on external assumptions.

Fix an integer $m\ge2$ and a finite directed graph; take closed subgraphs as contexts and families covering all cells as covers. For the comparison cover, choose one in which the underlying undirected graph of each cover member is a tree and each nonempty intersection is connected. Take $\{0,\ldots,m-1\}$ as the set of state values, and take the cyclic shift $t$ advancing by $1$ as the primitive operation. Actual composition shows $t^m=1$ and that $t^0,\ldots,t^{m-1}$ are pairwise distinct. Assign to each edge $e$ a fixed operation $a_e=t^{c_e}$, and define an actual repair state to be a family of cyclic operations $p_v$ at the vertices satisfying the Law $p_t=a_ep_s$.

Since each cover member is a tree, set the operation at a root to the identity and define $p_v$ along the unique path from the root by composing $a_e$ in the forward direction and $a_e^{-1}$ in the reverse direction. Because a tree has no cycles, no conflict arises, producing an actual local state $p_i$ satisfying the Law on every edge. Its value at $0$, $e_{i,v}=p_{i,v}(0)$, satisfies $e_{i,t}-e_{i,s}=c_e$, yielding an equational local lift as well. Their restrictions provide local states on all nonempty intersections.

On the semantic side, take the supported Atoms on a nonempty region to be the uniform families $s$ placing the same cyclic operation at every vertex. This acts on states by $p_v\mapsto s_vp_v$, preserving the Laws, with restriction given by forgetting components. Since cyclic operations commute, this action extends to an abelian group action of $F$ commuting with restriction. Take a single common label as the underlying Atom. Generate the repair relations $R_{\mathrm{rep}}$ by $[1]$ for the identity family and the product coherence relations $[s]+[s']-[ss']$. By actual composition these act trivially, every repair word normalizes via these relations to a single generator $[s]$, and inverses are recovered as $[s^{-1}]=-[s]$. Nothing up to this point refers to observation rings or residual quotients.

On the equational side, set the observation ring to be $O_E(U)=\mathbb Z$ on nonempty regions, with identity restrictions between nonempty regions. Take one required equation, one underlying Atom, and the period integer $\nu=m$ as the symbolic violation coordinate. Define the residual for an integer word reading $n\in\mathbb Z$ to be $\epsilon_n=n$ on all nonempty regions. Since the reading $n$, equation index, and underlying Atom are preserved as-is, residuals commute with restriction. Hence the quotient generated from primitive coordinates is

```math
I_{\mathrm{Ob}}^E(U)=mO_E(U),\qquad
Q_E(U)=O_E(U)/mO_E(U)
       =\mathbb Z/(m)\qquad(U\ne\varnothing).
```

The map from $\mathbb Z$ to the quotient is surjective with kernel $m\mathbb Z$. Again, this is computed solely from equational coordinates without using the semantic word quotient. Equational lifts are vertexwise residue values $x_v$ satisfying $x_t-x_s=c_e$. Uniform addition of residue values is a group action commuting with restriction. Since the difference of two solutions is equal at both endpoints of every edge, it is constant on each connected cover member and nonempty intersection, so $Q_E$ as computed above acts freely and transitively.

We define the comparison map between the two sides as follows. Evaluate a supported Atom $s$ at all points to extract from $s_v=t^{n_s}$ the unique integer $0\le n_s<m$ as its reading; restriction to a nonempty region preserves the same reading. Set $\chi(s)=[\epsilon_{n_s}]=[n_s]$. Normalizing any word to $[s]$, if its image is $0$, then $n_s$ is a multiple of $m$, which within $0\le n_s<m$ forces $n_s=0$, i.e., $s=1$, so the original word lies in $R_{\mathrm{rep}}$. This proves completeness of repair relations ($\ker\widetilde\chi\subseteq R_{\mathrm{rep}}$) from primitive permutations. Conversely, any element of $Q_E$ is obtained by lifting a representative integer $n$ to $s_v=t^n$, proving completeness of equational generators ($\mathop{\mathrm{im}}\nolimits\widetilde\chi=Q_E$).

The map $\beta(p)_v=p_v(0)$ sends actual states to equational lifts. Evaluating $p_t=a_ep_s$ at $0$ gives $x_t-x_s=c_e$, and conversely residue values $x_v$ recover the actual operations $p_v=t^{x_v}$. Evaluation at all points shows these maps are mutually inverse, and actual composition gives $\beta(sp)=[n_s]+\beta(p)$. Moreover, for any two actual states $p,p'$, setting $s_v=p'_vp_v^{-1}$ gives $s_t=s_s$ by commutativity of cyclic operations and the Law, so connectedness yields the same $s$ at all vertices, proving local transitivity on cover members and all nonempty intersections.

Furthermore, any family of local states whose actual operations agree on shared vertices glues uniquely across all vertices. Since each edge and its endpoints belong to at least one cover member where the Law holds, the glued state satisfies the Law on all edges. Thus the sheaf condition (strict matching condition) for actual states is also proved. For the empty graph, taking the zero ring as observation ring, $0$ as residual, and only the identity family as supported Atom makes both coefficients zero and both state sets the singleton of the empty family. Consequently, this family satisfies all hypotheses of Theorem 12.6 completely from primitive inputs. Note that the coefficient $M_{\mathrm{sem}}$ constructed from uniform operations need not be a sheaf for arbitrary covers containing disconnected regions; what the proof uses is the coefficient presheaf on the specified intersection diagram $\mathcal U_\cap$ together with the matching condition for actual states.

A nonzero designated obstruction class is also easily realized in this same family. On the $4$-vertex directed cycle $0\to1\to2\to3\to0$, set $c_{01}=c_{12}=c_{23}=0$ and $c_{30}=1$, and cover it by four regions $U_0,U_1,U_2,U_3$, each consisting of one edge and its endpoints. The nonempty double intersections are only the shared vertices of adjacent edges, and all triple intersections are empty. Choosing the local state that is $0$ at the source and $c_e$ at the target of each edge, the differences on the four ordered overlaps $01,12,23,03$ are $(0,0,0,1)$. The differential of a $0$-cochain is $(b_1-b_0,b_2-b_1,b_3-b_2,b_3-b_0)$, whose image consists of quadruples satisfying $r_{01}+r_{12}+r_{23}-r_{03}=0$. Hence $\check H^1\cong\mathbb Z/m\mathbb Z$, and the designated class above is $-1$, which is nonzero. Directly in terms of actual operations, the Law around the cycle demands $p_0=tp_0$, which admits no global state since $t\ne1$. This designated class matches precisely on both sides via $\Phi$ and $\beta$.

In Chapter 11, the correction sheaf for the problem of moving actual edges themselves is $Z_S^1=\ker(d^1:C_S^1\to C_{\mathrm{fix}}^2)$. When applying SAGA to that problem as well, one similarly constructs the generated quotient of the primitive equation system and the correspondence with supported Atoms, and verifies the two completeness conditions.

### Groupoids and secondary gluing obstructions

When the objects being lifted form a groupoid with nontrivial automorphisms rather than a set, isomorphisms may exist on double intersections yet fail to cohere on triple intersections. The obstruction appears as a Čech $2$-cocycle with values in the automorphism sheaf.

**Proposition 12.7 (Abelian automorphisms and bigrading).**
Use the same finite inclusion cover $\mathcal U=(U_i\subseteq W)$ as in Theorem 12.5. Fix a total order on the cover indices, taking Čech cochains on intersections with $i_0<\cdots<i_p$. Specify $g_{ij}$ for $i<j$ and extend by $g_{ji}=g_{ij}^{-1}$ and $g_{ii}=1$. Writing $\iota_{p_i}:A|_{U_i}\xrightarrow{\sim}\mathrm{Aut}(p_i)$ for the identification of the automorphism sheaf, the conjugation compatibility below means $g_{ij}\iota_{p_j}(a)g_{ij}^{-1}=\iota_{p_i}(a)$ for every section $a$ on the overlap.
Assume that the groupoid of actual lifts satisfies effective descent, and that we are given local objects $p_i$ on each cover member and isomorphisms $g_{ij}:p_j\to p_i$ on double intersections. When the automorphism sheaves can be identified with a sheaf of abelian groups $A$ compatibly with conjugation and restriction, the elements $c_{ijk}=g_{ij}g_{jk}g_{ik}^{-1}$ on triple intersections define a Čech $2$-cocycle with coefficients in $A$. Vanishing of its cohomology class is equivalent to the ability to correct the overlap isomorphisms $g_{ij}$, keeping the local objects $p_i$ fixed, so as to construct a global object.

**Proof.**
Comparing the two parenthesizations of the composition of isomorphisms on quadruple intersections yields the cocycle condition $\check d c=0$. Correcting the overlap isomorphisms $g_{ij}$ by $a_{ij}\in A$ changes $c$ by $\check d a$. Hence if the cohomology class is $0$, the overlap isomorphisms can be modified to satisfy the cocycle condition, and effective descent yields a global object. Conversely, if local identifications with a global object exist, the ratios of those local identifications compared to the original $g_{ij}$ provide the required correction. Note that this takes as input isomorphisms defined on entire double intersections; when passing to a refinement of the cover, one likewise requires isomorphisms to be chosen on all double intersections of the refinement. □

For all projection-kernel repairs of Chapter 11, one forms the double complex $\check C^p(\mathcal U,C^q)$ with internal degree $q$ and cover degree $p$, and total differential $d_{\mathrm{Tot}}=\check d+(-1)^p d$. Local corrections $h_i$ and overlap re-identifications $b_{ij}$ form an element of total degree $1$, and the three conditions

**Equation (12.3)**

```math
d h_i=-\delta_i,\qquad h_j-h_i=d b_{ij},\qquad
b_{ij}+b_{jk}=b_{ik}
```

combine into the single equation $d_{\mathrm{Tot}}(h,b)=-\delta$. For each cell, the set of cover indices containing it forms the full vertex set of a simplex, and contracting to a single vertex makes the augmented Čech complex contractible. Hence for each degree $C^q$ (a direct product of values over all cells), the augmented sequence is exact, and the comparison map from the internal complex to the total complex is a quasi-isomorphism. This allows comparing the same designated obstruction class $[\delta]$, all solutions, and all re-identifications of Chapter 11 on the total complex. By contrast, the scoped $C_S^0$ carries the condition $(d^0b)_e=0$ on forbidden edges, so this degreewise contractibility does not generally apply; recovery in that case proceeds via the strict matching of Theorem 11.7.

### Comparison with lifting of affine operations over coefficient rings

Finally, we verify how the relative cell complex of Chapter 11 and the cotangent-complex lifting obstruction of Section 12.2 agree for lifting affine operations over coefficient rings.

Fix a commutative ring $k$, finite free $k$-modules $A_v$, and linear isomorphisms $\rho_e$ for each edge. Over each $k$-algebra $T$, take the actual operations to be affine maps between $A_v\otimes_kT$ with linear core fixed to $\rho_e\otimes 1$. Take a square-zero extension $R'\to R$ with kernel $M$, and let actual edges over $R$ satisfy the Laws. Take the designated face comparison morphisms to be translations, and specify beforehand their lifts to $R'$ together with lifts on the fixed part satisfying the Laws. Assume that the face relations of linear components and the $3$-cell coherence of designated comparison morphisms also hold over $R'$. Consider first the case where all projection-kernel corrections are allowed, taking comparison morphisms that preserve the linear core as the identity, reduce to the identity, and are the identity on the fixed part.

Using free bases of each $A_v$, lift the translation component of each edge to $R'$ to construct reference edges $\widetilde L'_e$ (using the specified lifts on the fixed part). Since the Laws hold over the reduction $R$, the defect $\delta_M$ of actual composition lies in $A_{t(f)}\otimes_kM$. Every other lift is uniquely written as $\tau_{h_e}\widetilde L'_e$ with $h_e\in A_{t(e)}\otimes_kM$ (because $\ker(A_v\otimes_kR'\to A_v\otimes_kR)=A_v\otimes_kM$ holds coordinatewise for finite free modules). Every comparison morphism is likewise a unique translation $b_v\in A_v\otimes_kM$ by the linear-core and reduction conditions. Computing actual path compositions and conjugations, all conditions for Laws and comparison morphisms become

```math
d^1h=-\delta_M,\qquad h'=h+d^0b.
```

The $3$-cell coherence of actual comparison morphisms gives $d^2\delta_M=0$ by the same calculation as Lemma 11.3. Hence extraction and reconstruction via $\tau_h,\tau_b$ mutually recover all independently defined actual lifts and all morphisms. Shifting the relative cell complex $C_M^q=C_{\mathrm{fix},k}^q\otimes_kM$ down in degree by $1$ as
$D^{-1}=C_M^0,\ D^0=C_M^1,\ D^1=C_M^2,\ D^2=C_M^3$
(with the same differential signs), the obstruction is $H^1(D)=H^2(C_M)$, the set of isomorphism classes when nonempty is an $H^0(D)=H^1(C_M)$-torsor, and the automorphism group is $H^{-1}(D)=H^0(C_M)$. When a permitted scope $S$ is also specified, one directly imposes $h_e=0$ and $(d^0b)_e=0$ with coefficients in $M$ on forbidden edges, forming the same complex as Equation (11.4).

To compare this with the framework of Theorem 12.2, introduce a base ring $k_{\mathrm{fix}}$ representing the fixed coefficients specified over $R'$. Specifically, take $k_{\mathrm{fix}}$ over $k$ generated by variables for the coefficients of fixed edges and designated comparison morphisms subject to the Laws on the fixed part, inverse-matrix equations for linear isomorphisms, and $3$-cell coherence, together with the ring morphism $k_{\mathrm{fix}}\to R'$ sending them to the specified values (whose composition with reduction gives the $k_{\mathrm{fix}}$-algebra structure of $R$). The variable coefficients of this relative chart are the translation components of edges outside the fixed part. Thus Theorem 12.2 applies over $k_{\mathrm{fix}}$-algebras without assuming that the fixed lifts come from the original $k$.

Its primitive residual is $r=\delta_M$, and its correction equation is $du=-r$. Evaluating a relation-preserving linear map $I/I^2\to M$ on the generating equation of each face yields an element of $C_M^2$, which lies in $\ker d^2$ because it preserves the $3$-cell syzygies. Since changes by derivations are likewise $d^1u$, the designated obstruction class of the cotangent complex maps to $[\delta_M]\in H^2(C_M)$, and its vanishing agrees with the existence of the same actual lifts. Note that when classifying all lifts as scheme points, bases and identifications are fixed and vertex re-identifications are excluded; that set of lifts is the derivation torsor of Theorem 12.2 and is distinct from the isomorphism classes of the groupoid retaining all comparison morphisms.

**Example 12.8 (Nontrivial torsor of local lifts).**
In the protocol of Chapter 13, set $a_{2j}=1$ and $a_{2j+1}=0$. Solutions to the equations $c_n-2c_{n+1}=a_n$ exist on each of the open sets $D(2)$ and $D(3)$, yet their difference is $[-1/3]\in\mathbb Z[1/6]/\mathbb Z[1/2]$, which is nonzero. In [Section 13.4](../ch13-fragments-and-globalization/), we explicitly compute and compare the actual operations, local solutions, the Čech class of their difference, and the square-zero lifting obstruction from the same primitive input.

## 12.5 Derived Intersections of Multiple Laws and Tor

When two families of primitive Laws are imposed simultaneously on the same ambient ring, not only the space of common solutions (the classical intersection) appears, but also higher-order structure measuring the redundancy or non-transversality of their intersection, manifesting as the Tor groups of the derived tensor product.

**Theorem 12.9 (Derived intersection of primitive Laws).**
Give two families of primitive Laws on a common ambient ring $B$ from Chapter 5, and let $I_1,I_2\subseteq B$ be the ideals generated by all their respective residuals. For $A_i=B/I_i$ ($i=1,2$), one can construct the derived tensor product $A_1\otimes_B^{\mathbf L}A_2$ from a free resolution, whose cohomology groups are given by

**Equation (12.4)**

```math
H^0=B/(I_1+I_2),\qquad
H^{-j}=\mathop{\mathrm{Tor}}\nolimits_j^B(A_1,A_2),\qquad
\mathop{\mathrm{Tor}}\nolimits_1^B(A_1,A_2)\cong(I_1\cap I_2)/(I_1I_2).
```

Vanishing of all positive-degree $\mathop{\mathrm{Tor}}\nolimits_j^B(A_1,A_2)$ ($j\ge1$) is equivalent to the comparison morphism to the classical intersection $B/(I_1+I_2)$ being a quasi-isomorphism. $B$-flatness of one of the quotients $A_i$ is a sufficient condition for this. Also, if a finite generating sequence of $I_1$ is a regular sequence on both $B$ and $B/I_2$, then all positive-degree Tor groups vanish. Moreover, base change along a flat ring homomorphism $B\to B'$ commutes with this entire comparison.

**Construction and proof.**
Iterating surjections from free $B$-modules and resolving kernels produces a free resolution $F_\bullet\to A_1$, from which we form the complex placing $F_j\otimes_BA_2$ in degree $-j$. Lifting comparison morphisms on free generators constructs a chain equivalence with any other free resolution ([Appendix C.3](../appendix-c-homological-constructions/)). Hence the derived isomorphism type and cohomology groups of this complex do not depend on the choice of resolution. Degree $0$ is the ordinary tensor product $A_1\otimes_BA_2$, which is isomorphic to $B/(I_1+I_2)$ by the universal property of ring morphisms annihilating both ideals.

From the long exact sequence obtained by tensoring $0\to I_1\to B\to A_1\to0$ with $A_2$, $\mathop{\mathrm{Tor}}\nolimits_1^B(A_1,A_2)$ is isomorphic to the kernel of $I_1/I_1I_2\to B/I_2$, yielding the intersection quotient $(I_1\cap I_2)/(I_1I_2)$ of Equation (12.4). Vanishing of all positive-degree Tor groups is literally the condition that the augmentation map $A_1\otimes_B^{\mathbf L}A_2\to B/(I_1+I_2)$ is an isomorphism on all cohomology groups (a quasi-isomorphism).

If one factor is $B$-flat, tensoring a free resolution of the other preserves exactness, so all positive-degree Tor groups (negative-degree cohomology) vanish. When a generating sequence of $I_1$ is a regular sequence on both $B$ and $B/I_2$, its Koszul complex gives a free resolution of $A_1$ that remains exact in positive degrees after tensoring with $A_2=B/I_2$ (exactness is proved by induction on the length of the sequence, expressing the Koszul complex as the mapping cone of multiplication by the last element and using the non-zerodivisor property). Finally, flat base change $B\to B'$ preserves exactness of resolutions and cohomology, and associativity of the tensor product yields the same comparison.

On the semantic side of AAT, points of the ambient ring $B$ represent common ambient data of quantities and operations. Satisfying both primitive Law families simultaneously is equivalent to annihilating both residual ideals, hence corresponds to points of the classical intersection $B/(I_1+I_2)$. Changing the generating presentation of the Laws within the same ambient ring leaves the ideals invariant, and comparison of resolutions preserves the same primitive evaluations. When changing the ambient ring itself, one first specifies a comparison ring morphism and the images of the Laws before comparing. □

**Example 12.10 (Common solutions and additional intersection structure).**
Over a field $k$, take $B=k[t]$ and $I_1=I_2=(t)$. Tensoring the free resolution $[B\xrightarrow{t}B]$ of $B/(t)$ with $B/(t)$ yields the complex $[k\xrightarrow 0 k]$ with zero differential. Thus the classical intersection has the point $t=0$, while simultaneously $\mathop{\mathrm{Tor}}\nolimits_1^B\cong k$ is nonzero. As this example shows, Tor measures additional structure arising from redundancy or non-transversality of the intersection, not the nonexistence of common solutions. By contrast, for $B=k[x,y]$, $I_1=(x)$, and $I_2=(y)$, $x$ is also a non-zerodivisor on $B/(y)$, so all positive-degree Tor groups vanish and only the single point of the classical intersection remains.

## 12.6 Support and Order of Vanishing of Change Interactions

When several independent change parameters are varied simultaneously, Laws may remain satisfied whenever only a few parameters are moved, yet fail once more changes are combined. We characterize this phenomenon precisely using the supports of monomials in polynomial residuals.

**Theorem 12.11 (Identical preservation under partial changes).**
Place a primitive residual ideal $J$ on a free parameter chart $k[t_1,\ldots,t_m]$, with unchanged reference values $t_1=\cdots=t_m=0$. For any integer $0\le r\le m$, the Laws hold identically on every subchart obtained by keeping at most $r$ change parameters and resetting the rest to $0$ if and only if

**Equation (12.5)**

```math
J\subseteq\left(\prod_{i\in T}t_i:\ |T|=r+1\right),
```

where the right-hand side is taken to be the zero ideal when $r=m$.

**Proof.**
The kernel of the substitution morphism keeping only variables in a subset $S\subseteq\{1,\ldots,m\}$ and setting the others to $0$ is the ideal $(t_i:i\notin S)$. Call the set of variables appearing in a monomial its **support**. A polynomial lies in the kernel of substitution for all $|S|\le r$ precisely when every monomial with nonzero coefficient has support of size at least $r+1$: indeed, if a monomial with nonzero coefficient had support $S$ of size $\le r$, then under substitution onto $S$ that monomial would survive without canceling against any other monomial. Since every monomial of support size $\ge r+1$ is divisible by a squarefree product $\prod_{i\in T}t_i$ for some $|T|=r+1$, the intersection of all these kernels equals the ideal on the right-hand side of Equation (12.5). Applying this equivalence to every residual generator of $J$ yields the conclusion. Note that even when the base ring $k$ is a finite field, this equivalence holds verbatim because we test polynomial identities rather than agreement on finite tables of points. □

When the base ring $k$ is a field, the **order of vanishing** with respect to the maximal ideal $\mathfrak m=(t_1,\ldots,t_m)$ at the origin is the minimum total degree of a monomial appearing in a nonzero residual. Support size and order of vanishing are distinct: for example, $t^2$ and $t^3$ both involve $1$ change (support size $1$), yet have orders of vanishing $2$ and $3$, respectively. The monomial $\mu\delta$ has minimum support size $2$ and order of vanishing $2$. By contrast, expanding $\mu\delta(1-\rho)$ around the unchanged reference $(\mu,\delta,\rho)=(0,0,0)$ gives minimum support size $2$ and order of vanishing $2$, along with a $3$-variable term $-\mu\delta\rho$. If one changes the fixed reference to $\rho=1$ and sets $s=\rho-1$, the residual becomes $-\mu\delta s$, whose minimum support size and order of vanishing at that reference both become $3$. Hence one must compute from the same primitive residual while explicitly specifying which values serve as the unchanged reference.

**Problem 12.12 (General nonlinear and non-abelian lifting comparisons).**
For general groupoids of realization families, change families, and constrained change families $\mathcal M,\mathcal C,\mathcal F$, construct simultaneously local resolutions relative to fixed data, overlap isomorphisms, and higher coherences. Derive the two completeness conditions and the sheaf condition for actual repairs in Theorem 12.6 from broader primitive operations beyond the cyclic-operation family. When automorphism groups are non-abelian, use higher descent retaining conjugation actions and investigate replacement conditions under which the problem reduces to a single abelian $H^2$. Additional coherence obstructions for infinite fragments are passed to the next chapter, while transport of derived intersections along readings and comparison with diagnostic coefficients are passed to Chapters 14–16.

Theorem 12.16 constructs the obstruction set and indeterminacy, including choices of pairwise corrections, for three multiple square-zero directions on finite-presentation charts over a field. Proposition 12.18 constructs the monodromy, conjugation, and correction formulas for non-abelian overlaps and connects them to gluing of realization families satisfying effective descent. The problems remaining beyond these are the following three:

- For general $\mathcal M,\mathcal C,\mathcal F$, generate repair groupoids preserving fixed conditions, permitted scopes, and higher coherences from primitive operations, and compare their deformation complexes.
- Derive the two completeness conditions and the sheaf condition for actual repairs in Theorem 12.6 beyond the family of cyclic operations.
- Characterize replacement conditions under which repair problems with non-abelian automorphisms reduce to a single abelian $H^2$.

## 12.7 Law-Generated Conormal Coefficients and First-Order Lifting of Designated Sections

We construct the coefficients and local lifts of Theorem 12.5 directly from primitive Law residuals. Fix a site with a sheaf of commutative rings $\mathcal O$ and a finite ordered cover $\mathcal U=(U_i\to W)$ whose finite fiber products over $W$ exist. The Čech complex of this section takes products of sections over fiber products indexed by all ordered index tuples (including repetitions), with differential given by the alternating sum of restrictions along projections omitting one index. Assume that local Law residuals map to the same residuals under restriction, and write $\mathcal I\subseteq\mathcal O$ for the ideal sheaf they generate—that is, the sheaf of sections that are locally finite $\mathcal O$-linear combinations of residuals. Define $\mathcal I^2$ to be generated by sections that are locally finite sums of products of sections of $\mathcal I$.

The quotients below are sheaf quotients; we do not assume in general that $(\mathcal O/\mathcal I)(V)=\mathcal O(V)/\mathcal I(V)$. From primitive residuals we obtain a sequence of sheaves of rings whose kernel is a square-zero ideal:

**Equation (12.6)**

```math
0\longrightarrow\mathcal N:=\mathcal I/\mathcal I^2
\xrightarrow{\iota}\mathcal E:=\mathcal O/\mathcal I^2
\xrightarrow{\pi}\mathcal Q:=\mathcal O/\mathcal I
\longrightarrow0.
```

As a sequence of sheaves of additive groups, this is exact: indeed, any section of $\mathcal Q$ is locally represented by a section of $\mathcal O$, so $\pi$ is surjective as a morphism of sheaves; if the image of a section of $\mathcal E$ is zero, its local representative lies locally in $\mathcal I$, and the difference of two representatives lies in $\mathcal I^2$, so $\ker\pi=\mathcal I/\mathcal I^2$; and the product of any two elements of the kernel lies in $\mathcal I^2$ and hence vanishes. This simultaneously generates both the conormal coefficient sheaf $\mathcal N$ and the comparison morphisms.

**Theorem 12.13 (First-order lifting with Law-generated conormal coefficients).**
Suppose a designated section $s\in\mathcal Q(W)$ lifts to $\mathcal E$ on each $U_i$. Then a choice-independent designated class

```math
\partial_{\mathcal U}(s)\in\check H^1(\mathcal U,\mathcal N)
```

is defined, whose vanishing is equivalent to the existence of a global first-order lift $\widetilde s\in\mathcal E(W)$ satisfying $\pi(\widetilde s)=s$. When the set of all lifts is nonempty, it is a torsor under $\mathcal N(W)=\check H^0(\mathcal U,\mathcal N)$. Note that what is lifted here is a designated **section** of the sheaf of rings.

**Proof.**
Choose local lifts $t_i\in\mathcal E(U_i)$ satisfying $\pi(t_i)=s|_{U_i}$. Since the kernel identification holds on sections over any region, on $U_{ij}=U_i\times_W U_j$ there exists a unique $n_{ij}\in\mathcal N(U_{ij})$ such that

**Equation (12.7)**

```math
\iota(n_{ij})=t_j|_{U_{ij}}-t_i|_{U_{ij}}
\qquad\text{(for each ordered pair }(i,j)\text{)}.
```

On triple intersections, $\iota(n_{jk}-n_{ik}+n_{ij})=0$, and injectivity of $\iota$ yields $\check d n=0$. Thus we may set $\partial_{\mathcal U}(s)=[n]$.

Any other choice of local lifts $t_i'$ is written as $t_i'=t_i+\iota(a_i)$ for unique $a_i\in\mathcal N(U_i)$. Then $n'_{ij}=n_{ij}+a_j|_{U_{ij}}-a_i|_{U_{ij}}$, so $[n']=[n]$. This calculation also covers changing local representatives and proves choice independence of the class constructed from the sheaves and maps of Equation (12.6).

If $[n]=0$, there is a $0$-cochain $a$ with $n=\check d a$. Then $t_i-\iota(a_i)$ agree on all double intersections and glue by the sheaf condition of $\mathcal E$ to a unique section $\widetilde s\in\mathcal E(W)$. Since $\pi(\widetilde s)$ and $s$ agree on every cover member, separatedness of $\mathcal Q$ gives $\pi(\widetilde s)=s$. Conversely, if a global lift exists, the differences of its restrictions vanish, so by choice independence the designated class vanishes.

Finally, the difference of any two global lifts lies uniquely in $\ker(\pi:\mathcal E(W)\to\mathcal Q(W))=\iota\mathcal N(W)$. Hence $a\cdot\widetilde s=\widetilde s+\iota(a)$ is a free and transitive action recovering all lifts. By the sheaf condition for $\mathcal N$, $\mathcal N(W)$ coincides with compatible families of sections over the cover members, i.e., $\check H^0(\mathcal U,\mathcal N)$. □

Sections admitting local lifts form an additive subgroup of $\mathcal Q(W)$. Adding local lifts of two such sections adds their differences in Equation (12.7), so $\partial_{\mathcal U}$ is a homomorphism on this subgroup. The entire coefficient group $\check H^1(\mathcal U,\mathcal N)$ and the designated class $\partial_{\mathcal U}(s)$ inside it must be distinguished.

**Example 12.14 (Vanishing and nonvanishing conormal coefficients on the same ambient ring).**
Take the finite topological space $X$ with six points $v_0,v_1,v_2,e_{01},e_{02},e_{12}$, where any open set containing $v_i$ must also contain the two incident points $e_{ij}$, and each singleton $\{e_{ij}\}$ is open. This defines a topology. The open sets

```math
U_i=\{v_i,e_{ij}:j\ne i\}\quad(i=0,1,2)
```

cover $X$, with $U_i\cap U_j=\{e_{ij}\}$ and empty triple intersection. Each $U_i$ is connected (any relatively open set containing $v_i$ is all of $U_i$, so it cannot be split into two nonempty relatively open sets). Each double intersection is connected, and through them $X$ is also connected.

Fix this open-set site and cover, and let the ambient sheaf of rings $\mathcal O$ be the sheaf of locally constant functions valued in $R=\mathbb F_2\times\mathbb F_2[\epsilon]/(\epsilon^2)$. Thus the ring on every cover member and double intersection is $R$, with identity restriction maps. Fix the ambient evaluations of two primitive ring-valued quantities $q_e,q_\eta$ to the global constants

```math
e=(1,0),\qquad \eta=(0,\epsilon),
```

and compare adopting the Law $q_e=0$ versus adopting the Law $q_\eta=0$. The site, cover, ambient ring, and restriction maps are identical; only the adopted Law and its residual generator change. Denote the ideal sheaves they generate by $\mathcal I_e,\mathcal I_\eta$.

Since $e^2=e$, we have $\mathcal I_e^2=\mathcal I_e$, so $\mathcal I_e/\mathcal I_e^2=0$ and hence its $\check H^1$ vanishes. On the other hand, $\eta\ne0$, $\eta^2=0$, and $R\eta=\{0,\eta\}\cong\mathbb F_2$. Hence $\mathcal I_\eta^2=0$, and $\mathcal I_\eta/\mathcal I_\eta^2$ is the sheaf of locally constant functions valued in $\mathbb F_2\eta$. Because the cover morphisms are inclusions, the cocycle conditions on repeated indices $(i,i,i),(i,j,i)$ give $c_{ii}=0$ and $c_{ji}=-c_{ij}$. Since the intersection of three distinct indices is empty, no further conditions arise. Choosing $\eta$ as basis, computing $\check H^1$ reduces to the alternating complex

```math
\mathbb F_2^3\xrightarrow{\check d^0}\mathbb F_2^3\longrightarrow0,
\qquad
\check d^0(a_0,a_1,a_2)=(a_1-a_0,a_2-a_0,a_2-a_1),
```

with coordinates on the right ordered as $01,02,12$. The linear map $p(c)=c_{01}-c_{02}+c_{12}$ annihilates the image of the differential. Conversely, if $p(c)=0$, setting $a_0=0,a_1=c_{01},a_2=c_{02}$ gives $\check d^0a=c$, so $\ker p=\mathop{\mathrm{im}}\nolimits\check d^0$. Since $p(1,0,0)=1$, we obtain

**Equation (12.8)**

```math
\check H^1(\mathcal U,\mathcal I_e/\mathcal I_e^2)=0,
\qquad
\check H^1(\mathcal U,\mathcal I_\eta/\mathcal I_\eta^2)
\cong\mathbb F_2.
```

This exhibits a zero/nonzero pair of coefficient groups obtained purely by changing the Law residual generator.

In this example, even though the second coefficient group is nonzero, the designated section $s=0$ lifts to the global section $0$, so $\partial_{\mathcal U}(0)=0$. Moreover, since $\mathcal Q$ is the sheaf of locally constant functions valued in $R/(\eta)$, every section on the connected space $X$ is constant, and taking any ring representative as a constant function yields a global lift. Hence the entire image of $\partial_{\mathcal U}$ is zero in this sequence, and the nonzero Čech class $[(1,0,0)]$ constructed above cannot be interpreted as a lifting obstruction of any specific section. By Theorem 12.13, each nonempty set of lifts is an $\mathbb F_2\eta$-torsor, and the difference of its two lifts is indeed $\eta$.

## 12.8 Mixed Obstructions of Two Changes and Triple Lifting

Using multiple square-zero parameters, one can preserve the tangent direction of each individual change while successively seeking pairwise corrections and a triple correction.

**Setup 12.15 (Multiple parameters and residual coefficients).**
Fix a field $k$, a finite presentation $A=k[x_1,\ldots,x_n]/I$, and a point $a:A\to k$ (for instance, a semantic chart with basis and fixed identifications as in Setup 12.1). Set the ambient tangent space to $V=k^n$ and the dual of the conormal module to

```math
E=\operatorname{Hom}_A(I/I^2,k),\qquad
J:V\longrightarrow E,\quad
(Jv)(f)=df_a(v),
```

and write $T=\ker J$ and $O=\operatorname{coker}J=\operatorname{Ext}^1_A(L_{A/k},k)$, where the last identification is by Theorem 12.2.

For $v,w\in V$ and $f\in I$, let $B_f(v,w)$ be the $st$-coefficient of $f(a+sv+tw)$. Similarly, let $C_f(v_1,v_2,v_3)$ be the $s_1s_2s_3$-coefficient of $f(a+s_1v_1+s_2v_2+s_3v_3)$. These are symmetric bilinear and symmetric trilinear, respectively, constructed by expanding monomials without dividing by $2$ or $6$.

When $v,w\in T$, the map $f\mapsto B_f(v,w)$ lies in $E$: indeed, since the first-order residuals vanish, $B_{gf}(v,w)=g(a)B_f(v,w)$, and the second-order coefficient of a product of two Laws also vanishes. Write $\overline B(v,w)$ for its class in $O$.

**Theorem 12.16 (Triple obstruction set and indeterminacy).**
Fix three directions $v_1,v_2,v_3\in T$.

1. For $i<j$, a $k[\epsilon_i,\epsilon_j]/(\epsilon_i^2,\epsilon_j^2)$-point with directions $v_i,v_j$ exists if and only if $\overline B(v_i,v_j)=0$.
2. Assume this condition holds for all pairs. For each pair, choose $w_{ij}\in V$ satisfying

   ```math
   Jw_{ij}+B(v_i,v_j)=0.
   ```

   Then the map

   ```math
   r_w(f)=C_f(v_1,v_2,v_3)
         +B_f(v_1,w_{23})+B_f(v_2,w_{13})+B_f(v_3,w_{12})
   ```

   belongs to $E$. As the choices of $w_{ij}$ vary over all possibilities, the set of classes $[r_w]\in O$ is the coset $\mathfrak o_3(v_1,v_2,v_3)=[r_w]+U_v$ of the subspace

   ```math
   U_v=\overline B(v_1,T)+\overline B(v_2,T)+\overline B(v_3,T).
   ```

3. Assume item 1 holds for all pairs. The set in item 2 contains zero if and only if there exists a point over

   ```math
   R_3=k[\epsilon_1,\epsilon_2,\epsilon_3]/
                   (\epsilon_1^2,\epsilon_2^2,\epsilon_3^2)
   ```

   with the three specified first-order directions. Hence the designated class $[r_w]\bmod U_v$ in $O/U_v$ decides the existence of a triple lift.
4. Under comparison between polynomial presentations of the same coordinate ring $A$ preserving the point $a$ and tangent directions, $\overline B(v_i,v_j)$ and $[r_w]$ correspond as the designated obstruction classes for the two-direction square-zero extension and for $R_3\to Q_2$ below, respectively. Consequently, the obstruction set, the indeterminacy subspace, and the designated quotient class all correspond.

**Proof.**
An ambient candidate for a two-parameter point has the form $a+\epsilon_iv_i+\epsilon_jv_j+\epsilon_i\epsilon_jw_{ij}$. The constant term vanishes at the base point and the linear coefficients vanish by the tangent condition. The only remaining coefficient is $Jw_{ij}+B(v_i,v_j)$, yielding the first equivalence.

Set $Q_2=R_3/(\epsilon_1\epsilon_2\epsilon_3)$. Choosing pairwise corrections for all pairs,

```math
a_2(x)=a+\sum_i\epsilon_iv_i+\sum_{i<j}\epsilon_i\epsilon_jw_{ij}
```

satisfies all Laws over $Q_2$. The kernel of $R_3\to Q_2$ is $k\epsilon_1\epsilon_2\epsilon_3$, whose square and product with the maximal ideal both vanish. Hence the residual of Theorem 12.2 lies in $E$. Collecting the triple coefficient in the monomial expansion gives precisely the displayed $r_w$: products of two quadratic corrections have degree $\ge4$ and do not appear, one quadratic correction paired with one linear direction gives the three $B_f$ terms, and three linear directions give the $C_f$ term.

The difference $t_{ij}=w'_{ij}-w_{ij}$ from another choice of pairwise corrections lies in $T$. The difference of residuals is

```math
r_{w'}-r_w=B(v_1,t_{23})+B(v_2,t_{13})+B(v_3,t_{12}),
```

where the three $t_{ij}$ can independently range over all of $T$. Hence the set of residual classes is precisely $[r_w]+U_v$.

Adding a final correction $\epsilon_1\epsilon_2\epsilon_3z$ changes the residual to $r_w+Jz$. Existence of a lift preserving the chosen pairwise corrections is equivalent to $[r_w]=0$, while existence allowing the pairwise corrections to be rechosen is $0\in\mathfrak o_3(v_1,v_2,v_3)$.

For presentation comparison, the square-zero extension in the two-direction case is
$k[\epsilon_i,\epsilon_j]/(\epsilon_i^2,\epsilon_j^2)\to k[\epsilon_i,\epsilon_j]/(\epsilon_i,\epsilon_j)^2$,
where the point on the right is determined by the two specified tangent directions and its obstruction is $\overline B(v_i,v_j)$. In the three-direction case, the totality of $Q_2$-points and their lifts to $R_3$ are defined as ring morphisms out of the coordinate ring $A$. Since the presentation comparison of Lemma C.1 sends each designated obstruction to the corresponding designated obstruction, the obstruction sets agree. Because the difference set of a nonempty coset is $U_v$ itself, the indeterminacy subspace and the designated quotient class also correspond. □

This proof holds in arbitrary characteristic and makes explicit the freedom to rechoose pairwise corrections among the three directions.

**Example 12.17 (All pairs lift yet the triple does not).**
Consider the Law $x_1x_2x_3-y^2=0$ at the origin with first-order directions

```math
x_1=-\epsilon_1,\qquad x_2=\epsilon_2,\qquad
x_3=\epsilon_3,\qquad y=0.
```

Every pair holds with no correction. Regardless of what pairwise corrections are added, the linear part of $y$ is zero, so $y\in\mathfrak m^2$ and hence $y^2=0$. Meanwhile, the triple coefficient of $x_1x_2x_3$ is always $-1$. Therefore no triple lift exists over any field.

For discrete changes $x_1=-1,x_2=1,x_3=1$ as well, choosing any pair and keeping the remaining $x_k$ at its reference value $0$ is satisfied by $y=0$. Combining all three demands $y^2=-1$, which is impossible over $\mathbb Z,\mathbb R,\mathbb F_3$ yet possible over $\mathbb C$. Infinitesimal deformations and discrete changes thus carry distinct coefficient conditions.

Also, for the Law $x^2=0$ in characteristic $2$, the mixed coefficient $B(v,w)$ above is always zero, yet the direction $x=\epsilon$ does not lift to $k[\epsilon]/(\epsilon^3)$. The mixed obstruction of independent square-zero parameters differs from the second-order obstruction of a single parameter.

## 12.9 Non-Abelian Overlaps and Triple Coherence

**Proposition 12.18 (Gluing from monodromy, conjugation, and correction).**
Take a family of realization groupoids whose descent for objects and all morphisms is effective with respect to a finite inclusion cover $(U_i)$. For the realization families of Chapter 10, imposing the declaration-cover conditions of Setup 10.1—in particular, that the entire references of each Law, operation domain, quantity, and designated witness lie in a single cover member—yields this effectiveness by Theorem 10.3. Fix a total order on the cover indices, objects $p_i$ on each $U_i$, and isomorphisms $g_{ij}:p_j\to p_i$ on all double intersections. Set $g_{ii}=1$ and $g_{ji}=g_{ij}^{-1}$, and restrict all expressions below to the common intersections.

Define the automorphism sheaves $A_i(V)=\operatorname{Aut}(p_i|_V)$ on each $U_i$, set $\psi_{ij}:A_j|_{U_{ij}}\to A_i|_{U_{ij}}$ by $\psi_{ij}(a)=g_{ij}ag_{ij}^{-1}$, and put $c_{ijk}=g_{ij}g_{jk}g_{ik}^{-1}$. Using conjugation $\operatorname{Ad}(c)(a)=cac^{-1}$, we have

```math
\psi_{ij}\psi_{jk}=\operatorname{Ad}(c_{ijk})\psi_{ik},
\qquad
c_{ijk}c_{ikl}=\psi_{ij}(c_{jkl})c_{ijl}.
```

Correcting $g_{ij}$ by $a_{ij}\in A_i(U_{ij})$ to $g'_{ij}=a_{ij}g_{ij}$ yields

```math
c'_{ijk}=a_{ij}\psi_{ij}(a_{jk})c_{ijk}a_{ik}^{-1}.
```

Hence gluing without changing the local objects is possible if and only if there exist corrections $a_{ij}$ making the right-hand side equal to $1$ on all triple intersections. Specifying corrections independently for $i<j$ and setting $g'_{ii}=1$ ($a_{ii}=1$) and $g'_{ji}=(g'_{ij})^{-1}$ in the reverse direction, it suffices under this convention to impose the condition for $i<j<k$.

The groupoid whose objects are corrected coherent families and whose morphisms are families of local automorphisms satisfying

```math
b_i g'_{ij}=g''_{ij}b_j
```

is equivalent to the full subgroupoid of global objects whose restriction to each $U_i$ is isomorphic to $p_i$.

**Proof.**
The first identity follows by expanding the three conjugations. Expanding both sides of the second yields $g_{ij}g_{jk}g_{kl}g_{il}^{-1}$. The correction formula follows by substituting into $g'_{ij}g'_{jk}(g'_{ik})^{-1}$ and using $g_{ij}a_{jk}=\psi_{ij}(a_{jk})g_{ij}$.

The condition $c'=1$ is precisely the descent coherence condition $g'_{ij}g'_{jk}=g'_{ik}$. When the three indices are distinct, composing both sides of the ascending equation with appropriate inverses yields the equation for any ordering; when indices repeat, it follows from the diagonal and reverse conventions. Assembly of objects under effective descent yields a global object, and assembly of morphisms establishes a bijection between the displayed families $b_i$ and global comparison morphisms (for the families of Chapter 10, Theorem 10.3 constructs both). Conversely, choosing local identifications for any global object whose restrictions are isomorphic to $p_i$ yields coherent $g'_{ij}$, each uniquely written as $a_{ij}g_{ij}$, and different choices of local identifications are linked by morphisms given by $b_i$. This establishes full faithfulness and essential surjectivity. □

Changing the vertex identifications by $h_i:p_i\to\widetilde p_i$ transforms the monodromy to $h_i c_{ijk}h_i^{-1}$. Thus in the non-abelian case, one does not treat the monodromy values as elements of an abelian group independent of identifications, but retains both conjugation and the correction formula. When the automorphism sheaves identify with abelian coefficients compatibly with conjugation, the correction formula becomes the additive Čech equation, recovering Proposition 12.7.

**Example 12.19 (Existence of an integration target is a separate condition).**
Consider the category whose objects are

```math
\{\varnothing,\{1\},\{2\},\{3\},\{1,2\},\{1,3\},\{2,3\}\}
```

ordered by inclusion, with a unique morphism $S\to T$ whenever $S\subseteq T$. Here $\varnothing$ is a single object (the empty set), not an empty intersection of a cover. Specify the morphisms from the base $\varnothing$ to the three objects $\{1\},\{2\},\{3\}$. A **common upper bound** of a chosen subfamily is an object $T$ receiving morphisms from every object in the subfamily; a **diagram completion** in this example consists of adjoining such a $T$ together with the morphisms. Since there is at most one morphism between any two objects, the required diagrams commute automatically.

Any two of the three objects have their union as a common upper bound, yet the object $\{1,2,3\}$ containing all three does not exist in this category, so no triple completion exists. All automorphisms are the identity. Hence the existence of general diagram completions cannot be decided by automorphism monodromy alone. This category is not endowed with the cover and effective-descent structure of Proposition 12.18, and does not substitute for that proposition's hypothesis of assembling a global object from coherent local objects.

## 12.10 Lifting Specified Requirements and Smooth Open Sets

Changeability depends not only on current observations, but also on the family within which future requirements are to be realized. We therefore separate requirement coefficients $t$ from internal coefficients $z$ that may be rechosen.

**Proposition 12.20 (Obstruction to a specified first-order requirement).**
Over a field $k$, take $F=(F_1,\ldots,F_r)\in k[t_1,\ldots,t_m,z_1,\ldots,z_n]^r$ and a solution $(t_0,z_0)$, and specify a requirement $t=t_0+\epsilon\tau$. There exist internal coefficients $z=z_0+\epsilon u$ over $k[\epsilon]/(\epsilon^2)$ satisfying this requirement if and only if

```math
[J_t\tau]=0\quad\text{in }\operatorname{coker}J_z.
```

When solvable, the set of all solutions is a torsor under $\ker J_z$. Here both Jacobian matrices are evaluated at $(t_0,z_0)$.

**Proof.**
Expanding the polynomials gives
$F(t_0+\epsilon\tau,z_0+\epsilon u)=\epsilon(J_t\tau+J_zu)$,
so the necessary and sufficient condition is solvability of $J_zu=-J_t\tau$. The torsor claim follows from the difference of two solutions and translation by arbitrary kernel vectors.

Fixing the requirement ring morphism $k[t]\to k[\epsilon]/(\epsilon^2)$ and applying Theorem 12.2, the value of the residual on each generator is $J_t\tau$. The space of relation-preserving residuals $\operatorname{Hom}(I/I^2,k)$ injects into $k^r$ by evaluation on generators, and the image of the differential matches the image of $J_z$. Since this injection induces an injection on cokernels, the vanishing criterion above agrees with the vanishing criterion for the designated obstruction of the cotangent complex. □

**Theorem 12.21 (Realizing requirements on a standard smooth chart).**
Take a commutative ring $B$, a polynomial system $F_1,\ldots,F_r\in B[u_1,\ldots,u_s,z_1,\ldots,z_r]$, and $\Delta=\det(\partial F_i/\partial z_j)$, and set

```math
A=\bigl(B[u,z]/(F_1,\ldots,F_r)\bigr)[\Delta^{-1}].
```

We call this a standard smooth chart of relative dimension $s$. The following hold:

1. For any $B$-algebra $R$ and nilpotent ideal $N\subset R$, every $B$-algebra morphism $A\to R/N$ lifts to $A\to R$. Once a lift of the free coefficients $u$ is specified, the lift of $z$ is unique.
2. If $R$ is a Henselian local ring and $N\subseteq\mathfrak m_R$, the same conclusion holds without assuming nilpotence of $N$. In particular, this applies to $\mathfrak m_R$-adically complete local rings.
3. On the ring before localization, $A_0=B[u,z]/(F)$, the Fitting ideal $\operatorname{Fitt}_s(\Omega_{A_0/B})$ of the module of relative differentials is the ideal of $r\times r$ minors of the full Jacobian matrix. The complement of its zero locus $D(\operatorname{Fitt}_s(\Omega_{A_0/B}))$ is covered by such charts. Both the Fitting ideal and this open set commute with arbitrary base change.

**Proof.**
First assume $N^2=0$. Lift the free coefficients $u$ as specified and lift $z$ arbitrarily; the residual lies in $N^r$. Since $\Delta$ is a unit in $R/N$ and units modulo a nilpotent ideal are units in $R$, $J_z$ is invertible. Adding the correction $-J_z^{-1}F\in N^r$ kills the residual because quadratic terms vanish. Uniqueness also follows by applying $J_z$ to the difference. When $N^q=0$, repeat this along the square-zero extensions $R/N,R/N^2,\ldots,R/N^q=R$. This proves 1. The case $s=0$ (absorbing $u$ into the base) is a standard étale chart with simple roots.

For 2, substitute the specified $u\in R^s$ and lift the simple root over the residue field to $z\in R^r$ by Henselianity. Its image in $R/N$ and the originally specified solution have the same residue root. Applying the difference-matrix argument of Lemma C.12 to the local ring $R/N$ shows that the two coincide, so it lifts the specified solution over $R/N$ itself. Uniqueness follows from the same argument over $R$. Henselianity of complete local rings was proved in Lemma C.12.

For 3, by the Leibniz rule for derivations and $dF_i=0$,

```math
A_0^r\xrightarrow{J^{\mathsf T}}A_0^{s+r}
 \longrightarrow\Omega_{A_0/B}\longrightarrow0
```

gives a presentation of the module of differentials. Lemma C.11 yields the formula for the Fitting ideal. On the open set obtained by inverting any nonzero minor, taking the $r$ variables corresponding to its columns as $z$ and the remaining variables as $u$ produces a chart of items 1 and 2. Commutation with base change follows from Lemma C.11 and tensoring this presentation of the module of differentials. □

The requirements in this theorem are specified all the way through the morphism from the base ring $B$ to the test ring $R$. For example, the identity morphism on $B=k[t]/(t^2)$ is a smooth family requiring no choice of lift, yet the tangent direction $t\mapsto\epsilon$ cannot be extended to $t\mapsto q+\cdots$ over $k[[q]]$: the latter is a base requirement contradicting $t^2=0$.

Moreover, one must not take the Fitting ideal alone as a necessary and sufficient criterion for smoothness of an arbitrary family. For $B=\mathbb Z$ and $A=\mathbb F_p$, $\Omega_{A/B}=0$ and hence $\operatorname{Fitt}_0(\Omega)=A$, yet there is no $\mathbb Z$-algebra morphism $\mathbb F_p\to\mathbb Z/p^2$ lifting the identity point along $\mathbb Z/p^2\to\mathbb F_p$. Theorem 12.21 is a statement for charts with independent variables and an invertible Jacobian minor, whereas the pointwise equivalence of Theorem 12.4 uses that theorem's field and regular-sequence hypotheses.

**Example 12.22 (Same public behavior, different future requirements).**
Consider realizations with private coefficients $x,y$ satisfying the Law $xy=t$, a public state $q\in k$, a public operation $q\mapsto q+1$, and a public observation $q$. Starting from an inconsistent record $(x,y)=(1,1)$ for $t=0$ and allowing replacement of private coefficients, both $(1,0)$ and $(0,0)$ are repairs fixing the same defect. These two realizations $(x,y)=(1,0)$ and $(0,0)$ observe the exact same $q+n$ for every word of public operations from the same initial $q$.

However, for a new requirement $t=\epsilon$, the former realizes it via $(x,y)=(1,\epsilon)$, whereas any lift of the latter has $x=a\epsilon,y=b\epsilon$, whose product is zero and cannot realize $t=\epsilon$. In Proposition 12.20, $J_z=(y,x)$ and $J_t=-1$, so the cokernels at the two points are $0$ and $k$, respectively. This example shows that agreement of current public behavior does not imply agreement of liftability for specified future requirements.

Checking only to second order is also insufficient: for the Law $x^3=0$, the tangent direction $x=\epsilon$ extends to $k[\epsilon]/(\epsilon^3)$, yet fails to extend to $k[\epsilon]/(\epsilon^4)$, since $(\epsilon+a\epsilon^2+b\epsilon^3)^3=\epsilon^3\ne0$. This calculation holds in arbitrary characteristic.

**Proposition 12.23 (Eliminating an obstruction by changing the theory loses directions).**
Imposing the additional Law $y=0$ on the Law $xy=0$ maps the origin of the new theory to the origin of the original theory. The new chart is $k[x]$, while the original chart is $k[x,y]/(xy)$. On tangent spaces, this morphism induces

```math
k\longrightarrow k^2,\qquad u\longmapsto(u,0),
```

and the first-order lifting obstruction space is zero on the new chart versus $k$ on the original chart. Hence removing the obstruction in this way is not a presentation equivalence of the same semantic object.

**Proof.**
Compute the conormal differential at the origin for both charts. For the polynomial ring $k[x]$, the conormal module is zero. For the original principal ideal $(xy)$, the fiber of the conormal module is $k$, and the differential $(y,x)$ vanishes at the origin, so the cokernel of Theorem 12.2 is $k$. The map on tangent spaces is given by the formula above from the differential of $y=0$, and is not surjective. Since a presentation equivalence mutually recovers the same points and lifts and sends tangent spaces and obstruction spaces isomorphically by Lemma C.1, this morphism cannot be a presentation equivalence. □


[Previous Chapter](../ch11-ariadne-relative-repairs/) · [Overall Structure](../) · [Next Chapter](../ch13-fragments-and-globalization/)
