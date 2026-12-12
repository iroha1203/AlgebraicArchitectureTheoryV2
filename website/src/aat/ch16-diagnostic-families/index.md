---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 16: Diagnostic Families and Obstruction Comparison"
heading: "Chapter 16: Diagnostic Families and Obstruction Comparison"
eyebrow: "Part V · Chapter 16"
abstract: "Constructs Law-valued diagnostic complexes from finite supports and readings, decomposes comparison defects via mapping cones and pushforward coefficients, establishes finite-root étale sheaf diagnostics over realization families, and connects diagnostic classes to actual repair obstructions through zero-reflection, Hodge/period readouts, torsion-preserving integer criteria, and spectral root descent."
description: "Complete English translation of Chapter 16 of the SHIGURE AAT monograph: diagnostic complexes, defect composition, pushforward-fiber decomposition, value coalescence, obstruction zero-reflection, Hodge decomposition, support-compatible re-presentations, integer torsion criteria, and spectral root descent."
order: 121
llmsLabel: "AAT Ch. 16: Diagnostic Families and Obstruction Comparison"
sourcePath: "docs/aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md"
---

Diagnosis is the operation of constructing a complex from the values and supports of designated Laws and reading off its cohomology classes.
On the other hand, obstructions accompanying actual repairs are constructed independently from concrete operations and mismatches between local states.
Only by explicitly constructing a comparison map connecting the two can we rigorously ask what the vanishing of a diagnostic class signifies for the feasibility of an actual repair.
In this chapter, we treat the composition of comparison defects, the decomposition into pushforward coefficients and local fibers, value coalescence over families of realizations, zero-reflection for designated obstructions, and readouts via dual evaluation and Hodge decomposition under a unified set of generation rules.
Furthermore, we construct lifts of designated corrections, support-compatible changes of presentation, and global comparisons from actual cell intersections, and proceed to finite decision criteria including integer torsion as well as diagnostic dimensions and the descent of spectral roots over families of realizations.
In addition to the base ring $k$ and the realization coefficient ring $R$, we specify a separate diagnostic coefficient ring $\Lambda$.

## 16.1 Designated Repair Problems and Diagnostic Complexes from Law Evaluation

We first define Law-valued diagnostic complexes from a finite set of Sources, readouts of Law values, and support data on a finite cell system, and we generate cochain maps from comparisons between coarse and fine readings.

**Definition 16.1 (Finite supports and Law-valued complexes).**
Take a finite set $S$ (the set of Sources) and a finite index set $L$.
For each $\ell\in L$, specify a map $\lambda_\ell:S\to W_\ell$ evaluated from expressions built out of primitive operations, quantities, and Laws.
This includes both the case of reading out residuals of mandatory Laws and the case of reading out operational values associated with designated Law inputs; which expression is evaluated is part of the specification of each $\lambda_\ell$.
A surjective reading $q:S\twoheadrightarrow T$ is **sufficient** for this evaluation if, for all $\ell\in L$ and all $s,s'\in S$,

```math
q(s)=q(s')\Longrightarrow\lambda_\ell(s)=\lambda_\ell(s').
```

In this case, there is a uniquely determined map $\bar\lambda_\ell:T\to W_\ell$ satisfying $\bar\lambda_\ell\circ q=\lambda_\ell$.

Next, give a finite cell system $K$ as data consisting of a set of vertices $K_0$, a set of oriented edges $K_1$, and a set of triangular faces $K_2$.
For each edge $e\in K_1$, specify a source $s(e)$ and a target $t(e)$; for each face $f\in K_2$, specify three edges $e_{01}(f),e_{02}(f),e_{12}(f)$, imposing the condition that the corresponding three vertices match (loops, parallel edges with distinct names, and distinct occurrences of the same edge are permitted).
The lower-dimensional cells belonging to a cell (the two endpoints of an edge, and the three edges and three vertices of a face) are called its **faces**.
Defining the differentials on the free chain modules by

```math
\partial_1[e]=[t(e)]-[s(e)],\qquad
\partial_2[f]=[e_{01}(f)]-[e_{02}(f)]+[e_{12}(f)],
```

we have $\partial_1\partial_2=0$ by cancellation of the three vertices.

Specify a support $T_v\subseteq T$ at each vertex $v\in K_0$, and define the supports of edges and faces as the intersections of the supports of their endpoints or three edges.
More generally, even under a general support assignment satisfying only the inclusion condition that the support $T_\sigma\subseteq T$ of each cell $\sigma$ is contained in the support of each of its faces, the following complex can be constructed in the same way, and the comparisons below also handle this general support assignment.

Each pair $a=(\ell,w)$ that actually occurs (with $w\in\lambda_\ell(S)$) is called a **label** (even for the same value $w$, distinct indices $\ell$ are regarded as distinct labels).
For each label $a=(\ell,w)$, define the visible sub-cell system $K_a$ and the complex $D_q^\bullet$ with diagnostic coefficient ring $\Lambda$ by

```math
K_a=\{\sigma\in K\mid
\exists t\in T_\sigma,\ \bar\lambda_\ell(t)=w\},\qquad
D_q^n=\bigoplus_a\Lambda^{(K_a)_n},\quad n=0,1,2,
```

and set all other degrees to $0$. Here $\Lambda^E$ denotes the module of $\Lambda$-valued functions on a finite set $E$.
By the support inclusion condition, $K_a$ is closed under taking faces, so the differential $d=\partial^\vee$ is well-defined as endpoint differences and alternating sums over the three edges.
Note that even if there are multiple support witnesses $t\in T_\sigma$ yielding the same label, the cell $\sigma$ has only a single coordinate for the label $a$.
We call this complex $D_q^\bullet$ the **Law-valued diagnostic complex**, and write its cohomology as $H^n(D_q)=\ker d^n/\mathop{\mathrm{im}}d^{n-1}$.

The connection to the side of declaration contexts is given by naming the finite cover $(U_i)$ of [Chapter 3](../ch03-contexts-and-local-models/) and its intersections.
Vertices correspond to cover elements, edges to chosen occurrences of double intersections, and faces to occurrences of triple intersections, keeping track of distinct occurrence positions even for the same intersection.
We define the support condition to be that the Law inputs, readouts, and witnesses of each Source can be read on the intersection; restricting to a declaration containing all references ensures that the restriction maps on both endpoints and on the three edges agree.
Under this correspondence, we verify the endpoint, face, and support conditions to construct the diagnostic complex. When dealing with any concrete cover, we use the same construction by specifying the cells corresponding to its intersection components and restrictions.

**Proposition 16.2 (Cochain maps from primitive comparisons).**
Take two readings $q_f,q_c$ that are sufficient for the same $S,L,\lambda$, and suppose $q_c=\rho q_f$ via a coarsening map $\rho$.
A cell correspondence $m$ from the fine cell system to the coarse cell system consists of a vertex map $m_0$ together with an assignment to each edge and each face of either an image or the degeneracy symbol $\bot$, subject to the following conditions:

1. **Edge compatibility**: Every nondegenerate edge (one with an image) preserves both endpoints, and the two endpoints of a degenerate edge (with image $\bot$) map to the same coarse vertex.
2. **Face compatibility**: Every nondegenerate face preserves its three edges, and for every degenerate face we have, in the coarse free abelian group,
   ```math
   [m_1e_{01}]-[m_1e_{02}]+[m_1e_{12}]=0,
   \qquad[\bot]=0.
   ```
3. **Support compatibility**: For every vertex and every edge or face $\sigma$ with an image,
   ```math
   \rho(T_\sigma^f)\subseteq T_{m(\sigma)}^c
   ```
   holds (note that when supports on both sides are generated by intersections of vertex supports, this condition for all cells follows automatically from the vertex condition $\rho(T_v^f)\subseteq T_{m_0v}^c$).

Then the above data generate a natural cochain map $F_m:D_{q_c}\to D_{q_f}$ across all labels.
This construction preserves the identity comparison and the composition of two comparisons, and commutes with restriction to common labels or support subsets.

**Proof.**
First we verify that in the intersection-generated case, the support condition on edges and faces follows from the vertex support condition.
An element in the support of a fine edge belongs to the supports of both of its endpoints, so its image under $\rho$ belongs to the supports of both endpoints of the corresponding coarse edge, and hence to the support of the coarse edge. Exactly the same argument holds for faces with respect to the intersection of their three edges. For general support assignments, we use hypothesis 3 directly.

Next we construct the cochain map $F_m$.
For a fine cell $\sigma$ visible for a label $a=(\ell,w)$, send a witness $t\in T_\sigma^f$ to $\rho(t)$.
By the condition $\bar\lambda^c_\ell\rho=\bar\lambda^f_\ell$ and the support inclusion condition 3, the coarse image $m(\sigma)$ of a nondegenerate fine cell $\sigma$ is also visible for the same label $a$.
On chains, we therefore define a linear map $m$ sending the basis element of a nondegenerate cell to the basis element of its image, and sending degenerate cells to $0$.
By condition 1 for edges and condition 2 for faces (preservation of the three edges for nondegenerate faces, or the zero-sum condition for degenerate faces), the chain map condition $m\partial=\partial m$ holds.
Taking duals yields the cochain map $F_m:D_{q_c}\to D_{q_f}$ which evaluates a coarse cochain at the image cell on nondegenerate cells and gives $0$ on degenerate cells.

We verify compatibility with composition and restriction.
For two-stage comparisons $m:K_1\to K_0$ and $n:K_2\to K_1$, a cell that ultimately has an image has an image at both stages, and the support inclusions compose. A cell that degenerates at either stage is made degenerate in the composite. Composing the images of basis elements preserves commutativity with the differential, giving $F_{mn}=F_nF_m$. For the identity comparison, the support condition is the identity inclusion on each support.
Moreover, when restricting to a coarse support subset $A\subseteq T_c$, we restrict the fine side to $\rho^{-1}A$. On a nondegenerate cell we have $\rho(T_\sigma^f\cap\rho^{-1}A)\subseteq T_{m(\sigma)}^c\cap A$, so transporting the same witnesses shows that the same formulas hold after restriction and commute with comparison. □

The following construction explicitly assembles a concrete cell comparison satisfying all hypotheses of Proposition 16.2 from a cover of a declaration context and a refinement thereof.

**Construction 16.2a (Concrete cell comparison from declaration covers and readings).**
Take a finite cover $(U_i)_{i\in I}$ of a declaration context $U$ and a refinement $(V_j)_{j\in J}$ thereof, and choose an index map $a:J\to I$ satisfying $V_j\subseteq U_{a(j)}$.
Equip both index sets $I,J$ with total orders, ordering $J$ by fibers of $a$ so that $a$ is weakly monotone.
Construct the cell systems from cover indices (vertices), distinct ascending pairs of indices (edges), and distinct ascending triples of indices (faces), assigning to each cell the corresponding intersection of declaration contexts.

Take finitely many Sources from the designated inputs, value graphs, and relation witnesses of [Chapter 14](../ch14-transport-along-readings/), and let $S$ be the resulting set.
For each $s\in S$, record a declaration support $J_s$ containing the dependencies and Law inputs needed to read that fact, and set $S_i^c=\{s\mid J_s\subseteq U_i\}$ and $S_j^f=\{s\mid J_s\subseteq V_j\}$.
Choose a combined primitive observation $r_f(s)$ and a partial readout $r_c(s)=p(r_f(s))$, and adjoin the common Law values $(\lambda_\ell(s))_\ell$ together with the indicator functions of support membership to define two readings

```math
q_c(s)=\bigl(r_c(s),(\lambda_\ell(s))_\ell,
                 (\mathbf1_{s\in S_i^c})_i\bigr),\qquad
q_f(s)=\bigl(r_f(s),(\lambda_\ell(s))_\ell,
                 (\mathbf1_{s\in S_i^c})_i,(\mathbf1_{s\in S_j^f})_j\bigr).
```

Take the codomains to be the actual images, and obtain $q_c=\rho q_f$ from projection and $p$.
Because the Law values are included as components, both readings are sufficient.
Define the vertex supports by $T_i^c=q_c(S_i^c)$ and $T_j^f=q_f(S_j^f)$, and generate the supports of edges and faces by intersection. Since membership information is retained in the components of the readings, the preimage of each support coincides strictly with the original $S_i^c,S_j^f$. Hence these supports accurately express that the fact of the same Source can be read on the corresponding declaration intersection.

Define the cell correspondence $m$ by setting the vertex map to $m_0=a$, sending an edge to the ascending edge of the images of its endpoints if those images are distinct and to $\bot$ if they coincide, and sending a face to the ascending face of the images of its three vertices if all three images are distinct and to the degeneracy symbol $\bot$ otherwise.
By the weak monotonicity of the index map $a$, the images of the three edges of a degenerate face are one of $(\bot,e,e)$, $(e,e,\bot)$, or $(\bot,\bot,\bot)$, satisfying the signed zero-sum condition of Proposition 16.2.
Moreover, $S_j^f\subseteq S_{a(j)}^c$ yields the inclusion of vertex supports, and intersection generation preserves the supports of all cells.
Thus a cochain map $F_m$ is constructed from primitive declarations, input tuples, and readouts.

For a three-stage refinement, retaining membership information for all stages ensures that the compositions of projections and cell images coincide strictly.
Likewise, for a complete renaming, one transports all pairs of declaration supports and Sources simultaneously, identifies $S$ via the resulting bijection, and applies the same construction.
Therefore, the restriction and observation morphisms of Chapter 14 and the comparisons of two paths having the same primitive components in Chapter 15 connect through this construction to comparisons of diagnostic complexes.
On the other hand, the case where a change of codomain merges distinct labels into one is distinguished from the fixed-label comparison here and is treated in Section 16.4.

Note that while mandatory residuals define the Lawful locus of [Chapter 5](../ch05-quantities-and-law-geometry/), the diagnostic complex is constructed from the chosen readouts and supports, so $H^1(D_q)$ can be nonzero even when all mandatory residuals vanish.
For example, when a single label supports all three edges of a triangle with no face, the rank of $d^0$ is $2$ and $D^1=\Lambda^3$, so over a field we have $H^1(D_q)\cong\Lambda$.
The nonvanishing of the diagnostic cohomology space itself and the nonvanishing of the obstruction class designated in it by a concrete repair problem are distinct pieces of information.

## 16.2 Kernels, Cokernels, Mapping Cones, and Composition

The difference in cohomology induced by a cochain map comparing coarse and fine readings can be quantitatively controlled by the mapping cone and a six-term exact sequence.

Define the **mapping cone** $\mathrm{Cone}(F)$ of a cochain map $F:D\to D'$ by

```math
\mathrm{Cone}(F)^n=D'^n\oplus D^{n+1},\qquad
d(y,x)=(d'y+Fx,-dx).
```

From the commutativity $d'F=Fd$ of $F$ with the differentials, one checks $d^2=0$.
The inclusion $y\mapsto(y,0)$ and the projection $(y,x)\mapsto x$ yield a short exact sequence $0\to D'\to\mathrm{Cone}(F)\to D[1]\to0$.
The standard connecting operation—lifting a cocycle and pulling its differential back to the kernel—induces a long exact sequence in cohomology (changing the lift changes the result only by a coboundary, so the class is unique, and the kernel at each spot coincides with the condition that a lift can be adjusted to a cocycle).
In low degrees, in particular, we obtain two short exact sequences:

```math
0\to\mathop{\mathrm{coker}}H^0(F)\to H^0(\mathrm{Cone}(F))
 \to\ker H^1(F)\to0,
\qquad
0\to\mathop{\mathrm{coker}}H^1(F)\to H^1(\mathrm{Cone}(F))
 \to\ker H^2(F)\to0.
```

The mapping cone captures the comparison difference across all degrees, and the kernel and cokernel in degree $1$ are specific consequences of it.
In what follows we work with finite-dimensional coefficients over a field, and write $J(f)=(\dim\ker f,\dim\mathop{\mathrm{coker}}f)$ for the defect dimension pair of a linear map $f$.

**Theorem 16.3 (Composition of defects).**
From finite Sources, a finite family of Law values, three sufficient readings, and two concrete comparisons as in Proposition 16.2, generate rational-coefficient maps $f:H^1(D_0)\to H^1(D_1)$ and $g:H^1(D_1)\to H^1(D_2)$.
Then the direct comparison map coincides with the composite $gf$, and there is a natural six-term exact sequence

```math
0\to\ker f\to\ker(gf)\xrightarrow{f}\ker g
 \xrightarrow{\delta}\mathop{\mathrm{coker}}f
 \xrightarrow{g}\mathop{\mathrm{coker}}(gf)
 \longrightarrow\mathop{\mathrm{coker}}g\to0.
```

Here we call $\delta(v)=[v]$ the **cancellation map**.
Setting $r=\mathop{\mathrm{rank}}\delta$, the dimension identities

```math
\dim\ker(gf)+r=\dim\ker f+\dim\ker g,\qquad
\dim\mathop{\mathrm{coker}}(gf)+r
 =\dim\mathop{\mathrm{coker}}f+\dim\mathop{\mathrm{coker}}g
```

hold. The same exact sequence and dimension identities hold for each label component per Law and for the standard preimage family of any coarse support subset.

**Proof.**
We write out each map in the six-term sequence explicitly. The first arrow is the inclusion $\ker f\hookrightarrow\ker(gf)$, the next is the restriction $x\mapsto f(x)$, the cancellation map is $\delta(v)=[v]\in\mathop{\mathrm{coker}}f$, and the two arrows between cokernels are $[v]\mapsto[g(v)]$ and $[w]_{\mathrm{im}(gf)}\mapsto[w]_{\mathrm{im}g}$, respectively. Changing representatives alters outputs only by elements in the corresponding images, so all maps are well-defined.

We verify exactness at each spot:
- For $x\in\ker(gf)$, having $f(x)=0$ is equivalent to $x\in\ker f$.
- For $v\in\ker g$, having $\delta(v)=0$ is equivalent to the existence of $x$ with $v=f(x)$; in that case $gf(x)=g(v)=0$, so $x\in\ker(gf)$.
- If $[v]\in\mathop{\mathrm{coker}}f$ satisfies $[g(v)]=0\in\mathop{\mathrm{coker}}(gf)$, then there exists $x$ with $g(v)=gf(x)$, and $v-f(x)\in\ker g$ gives a preimage of $[v]$ under $\delta$.
- The last map $\mathop{\mathrm{coker}}(gf)\to\mathop{\mathrm{coker}}g$ is clearly surjective, and its kernel consists of classes with $w\in\mathop{\mathrm{im}}g$, i.e., classes of the form $[g(v)]$.

This proves exactness at every spot of the six-term sequence. The dimension identities follow immediately by splitting the exact sequence into short exact sequences of images and kernels and taking alternating sums.
Furthermore, compatibility of concrete comparison composition and support restriction gives the same map by the basis calculation of Proposition 16.2, and finite direct sums over labels commute with taking kernels and cokernels, so the same result holds for each block component. □

For a cocycle $z\in D_1^1$, the condition $g[z]=0$ means that there exists an actual $0$-cochain $c$ satisfying $Gz=d_2c$.
Moreover, the condition that its class $[z]$ lies in $\mathop{\mathrm{im}}f$ means that there exist a coarse cocycle $x$ and an intermediate $0$-cochain $b$ satisfying $z-Fx=d_1b$.
Thus the cancellation map $\delta$ plays the role of removing, from among the cohomology classes killed by the second-stage comparison, those components that were already brought in by the first-stage comparison.

**Example 16.4 (Cancellation and two-stage comparisons).**
Consider $0\xrightarrow{f}\mathbb Q\xrightarrow{g}0$; then $J(f)=(0,1)$ and $J(g)=(1,0)$, whereas for the composite $J(gf)=(0,0)$.
The cancellation map $\delta:\mathbb Q\to\mathbb Q$ is the identity, so the two differences—the cokernel of the first stage and the kernel of the second stage—cancel completely.
In general, if both comparisons are isomorphisms then so is their composite, and if the first stage and the composite (or the second stage and the composite) are isomorphisms then the remaining morphism is also an isomorphism.
However, this example shows that vanishing of the defect of the composite alone does not allow one to conclude that the defects of both stages vanish.

## 16.3 Decomposition by Coefficients, Fibers, and Local Gluing

In the previous section we treated the composition of two-stage comparisons. In this section we decompose a single coarse-to-fine cell comparison $m:K_f\to K_c$ in detail, completely describing how the difference in cohomology is assembled from two ingredients: "the change in pushforward coefficients on the coarse side" and "the topology and gluing of local fibers over each coarse cell."

In this section we fix a single label or support subset and write $K_c,K_f$ for the coarse and fine cell systems of Proposition 16.2. We take coefficients in $\mathbb Q$ and use all fine cells in each degree as primitive indices.
We classify the fine cells according to the degeneracy of their images under $m$:

- Partition of edges: let $E_v$ be the set of degenerate edges, and $E_h$ the set of nondegenerate (mapped) edges.
- Partition of faces: let $F_v$ be the set of faces all of whose edges are degenerate, $F_m$ the set of degenerate faces in which only some edges map (mixed faces), and $F_h$ the set of nondegenerate (mapped) faces.

Comparing coefficients on the free basis in the zero-sum condition for degenerate faces in Proposition 16.2 shows that the images of the three edges of a degenerate face can only be $(\bot,\bot,\bot)$, $(\bot,e,e)$, or $(e,e,\bot)$.

**Construction 16.5 (Pushforward coefficients and local fibers).**
We construct the fiber over each coarse cell and the pushforward coefficient system determined by their connected components as follows.

1. **Fiber over each coarse cell**:
   - Over a coarse vertex $c$, define the cell system $\Phi_c$ consisting of the fine vertices $v$ with $m_0(v)=c$, the degenerate edges over $c$, and the faces over $c$ all of whose edges are degenerate.
   - Over a coarse edge $e$, define the graph $\Gamma_e$ whose vertices are the fine edges $a$ with $m_1(a)=e$, and whose edges are the mixed faces belonging to the coarse edge $e$. The edge corresponding to a mixed face connects $e_{02}$ among its three edges to the remaining nondegenerate edge $e_{01}$ or $e_{12}$.
   - Over a coarse face $F$, define the discrete set $\Psi_F=\{f\in F_h\mid m_2(f)=F\}$.
2. **Pushforward coefficient system**:
   Define vector spaces over the coarse cells by
   ```math
   G(c)=\mathbb Q^{\pi_0\Phi_c},\qquad
   G(e)=\mathbb Q^{\pi_0\Gamma_e},\qquad
   G(F)=\mathbb Q^{\Psi_F}.
   ```
   Taking both endpoints of a lifted fine edge gives maps $\pi_0\Gamma_e\to\pi_0\Phi_{s(e)},\pi_0\Phi_{t(e)}$ (the corresponding endpoints of a mixed face are either the same vertex or joined by a degenerate edge, so these maps are well-defined on connected components). Similarly, the three edges of a lifted face determine corresponding connected components of $\Gamma$. Taking pullback of functions as coefficient maps, the two coefficient maps routing through the three vertices of a face coincide. This is a cellular coefficient system preserving incidence occurrence positions, without requiring invertibility of the coefficient maps.
3. **Pushforward coefficient complex and comparison factorization**:
   Define the pushforward coefficient complex $P^\bullet$ by
   ```math
   P^0=\prod_cG(c),\quad P^1=\prod_eG(e),\quad P^2=\prod_FG(F),
   ```
   with differential given by endpoint differences and alternating sums over the three edges via the coefficient maps (cancellation at the three vertices makes this a complex).
   The cochain map $\eta:C\to P$ from the coarse complex $C=C^\bullet(K_c;\mathbb Q)$ sends the value on each coarse cell to the constant function on its lifted components.
   On the other hand, the map $\varepsilon:P\to C'$ into the fine complex $C'=C^\bullet(K_f;\mathbb Q)$ evaluates on the corresponding connected component for fine vertices, mapped edges, and mapped faces, and sets degenerate edges and degenerate faces to $0$. Because the values on the two nondegenerate edges of a mixed face agree on the same $\Gamma_e$-component and cancel, $\varepsilon$ is also a cochain map. Moreover, every component contains at least one fine cell on which evaluation takes place, so $\varepsilon$ is injective in every degree.
   The primitive comparison $u:C\to C'$ factors cell by cell as $u=\varepsilon\eta$.

These pushforward coefficients are assembled from locally constant functions obtained by gluing the lifts of each coarse cell along incidence relations (for instance, over a coarse edge, mixed faces identify the values on lifts of the edge).
For cell systems constructed from covers of contexts, these correspond respectively to compatibility conditions on lifts over cover elements, double intersections, and triple intersections.
Moreover, if a restriction of declarations preserves the same cells, supports, and degeneracy correspondences, these coefficient maps are also transported by the formulas restricting components.

The next theorem transfers the factorization $u=\varepsilon\eta$ to cohomology and strictly separates the kernel and cokernel of the primitive comparison $T=H^1(u)$ into the change $a=H^1(\eta)$ due to pushforward coefficients and the kernel of a connecting morphism $\tau$ on the compatibility space $\mathscr R$ of local fibers.

**Theorem 16.6 (Decomposition into coefficient difference and local fibers).**
From the data of Construction 16.5, one can construct a vector space $\mathscr R$ and a linear map $\tau:\mathscr R\to H^2(P)$, computable from the primitive matrices, fitting into a five-term exact sequence

```math
0\to H^1(P)\xrightarrow{b}H^1(C')\to\mathscr R
 \xrightarrow{\tau}H^2(P)\to H^2(C').
```

Setting $a=H^1(\eta)$, $b=H^1(\varepsilon)$, and $T=H^1(u)=ba$, we obtain an equality of kernels and a short exact sequence of cokernels:

```math
\ker T=\ker a,\qquad
0\to\mathop{\mathrm{coker}}a\to\mathop{\mathrm{coker}}T
 \to\ker\tau\to0.
```

Therefore, $T$ is an isomorphism if and only if $a$ is an isomorphism and $\tau$ is injective.

**Construction and proof.**
The proof proceeds in four stages: constructing the degenerate subcomplex $L_\bullet$, identifying $H^1(Q)\cong\mathscr R$ via a block matrix presentation, giving an explicit formula for the connecting morphism $\tau$, and deducing the consequences from the five-term sequence.

**1. Degenerate subcomplex and short exact sequence.**
Inside the fine chain complex, define the subcomplex $L_\bullet$ by

```math
L_0=\partial\mathbb Q[E_v],\quad
L_1=\mathbb Q[E_v]+\partial\mathbb Q[F_m],\quad
L_2=\mathbb Q[F_v]\oplus\mathbb Q[F_m].
```

By the classification of degenerate faces, $\partial L_2\subseteq L_1$ and $\partial L_1=L_0$, so $L_\bullet$ is a subcomplex with $H_0(L)=0$.
Set $Q=L^\vee$ for its dual complex, and consider the restriction of fine cochains $C'\to Q$. Because a basis of a subspace over a field can be extended to a basis of the whole space, this restriction map is surjective in every degree.
Computing the kernel of the restriction map degree by degree gives:

- In degree $0$, values agree at the two endpoints of every degenerate edge, so they descend to the connected components of $\Phi_c$.
- In degree $1$, values vanish on degenerate edges and agree on the two nondegenerate edges of every mixed face, so they descend to the connected components of $\Gamma_e$.
- In degree $2$, values vanish on degenerate faces, leaving functions on $\Psi_F$.

This coincides exactly with $\mathop{\mathrm{im}}\varepsilon$. Thus we obtain a short exact sequence of cochain complexes $0\to P\xrightarrow{\varepsilon} C'\to Q\to0$.
Since $H^0(Q)=\mathrm{Hom}(L_0/\partial L_1,\mathbb Q)=0$, we may place $0$ at the start of degree $1$ in the induced long exact sequence.

**2. Identification $H^1(Q)\cong\mathscr R$ via block matrices.**
We compute the remaining term $H^1(Q)$ explicitly from the local fibers over each coarse cell. Partitioning the primitive fine chain differentials into blocks with rows $(E_v,E_h)$ and columns $(F_v,F_m,F_h)$, we write

```math
\partial_1=(A\ B_0),\qquad
\partial_2=\begin{pmatrix}V&D&0\\0&B&H\end{pmatrix},\qquad
AV=0,\quad AD+B_0B=0,\quad B_0H=0.
```

Because the vertical chain complex is the direct sum of the chain complexes of $\Phi_c$ over all coarse vertices $c$, we have $\ker A/\mathop{\mathrm{im}}V=\bigoplus_cH_1(\Phi_c)$.
For any linear combination of mixed faces $y\in\ker B$, we have $ADy=-B_0By=0$, which defines a linear map

```math
\kappa:\ker B\longrightarrow\bigoplus_cH_1(\Phi_c),\qquad
y\longmapsto[Dy].
```

Subtracting the boundary of mixed faces from any cycle in $L_1$ leaves a vertical cycle, and a vertical cycle $v$ is a boundary in $L$ if and only if there exist $x,y$ such that $v=Vx+Dy$ and $By=0$.
Hence $H_1(L)=\mathop{\mathrm{coker}}\kappa$. Taking duals of finite-dimensional vector spaces (the identification of duals with cohomology can also be confirmed by the linear-algebraic proof in Section 16.6), evaluation on the same cycles yields a natural isomorphism

```math
H^1(Q)\cong\mathscr R:=
\ker\left(\kappa^\vee:\bigoplus_cH^1(\Phi_c)\to(\ker B)^\vee\right).
```

This constructs the space $\mathscr R$ and, via the connecting morphism of the short exact sequence, the map $\tau:\mathscr R\to H^2(P)$.

**3. Explicit formula for the connecting morphism $\tau$.**
Represent an element $r\in\mathscr R$ by a vertical cochain $z$ satisfying $zV=0$.
The compatibility condition defining $\mathscr R$ means $zD|_{\ker B}=0$, so we may extend the induced linear functional on $\mathop{\mathrm{im}}B$ to choose a horizontal cochain $\lambda$ satisfying $\lambda B=-zD$.
Then the differential of the fine cochain $(z,\lambda)$ vanishes on degenerate faces and equals $\lambda H$ on nondegenerate faces, so the connecting morphism is explicitly given by

```math
\tau(r)=[\lambda H]\in H^2(P).
```

Any difference in the choice of $\lambda$ annihilates $B$, hence lies in $P^1$, and its image under $H$ lies in the coboundary image of $P$. Moreover, replacing the representative $z$ by $z+\gamma A$ allows us to replace $\lambda$ by $\lambda+\gamma B_0$, which yields the same cohomology class since $B_0H=0$. Thus this formula is independent of the choice of representatives and agrees directly with the definition of the connecting morphism via lifting and differentiating in the short exact sequence. Consequently, the claimed five-term sequence is exact (for instance, if $\tau(r)=0$, one can cancel the differential of the lifted cochain by an element of $P^1$ to explicitly construct a fine cocycle).

**4. Decomposition of kernel and cokernel.**
From the five-term exact sequence above, $b=H^1(\varepsilon)$ is injective and $\mathop{\mathrm{coker}}b\cong\ker\tau$.
Applying Theorem 16.3 to the composite $T=ba$, the domain $\ker b$ of the cancellation map is $0$, so we immediately obtain $\ker T=\ker a$ and the short exact sequence $0\to\mathop{\mathrm{coker}}a\to\mathop{\mathrm{coker}}T\to\ker\tau\to0$.
Taking dimensions gives

```math
\dim\ker T=\dim\ker a,\qquad
\dim\mathop{\mathrm{coker}}T
 =\dim\mathop{\mathrm{coker}}a+\dim\ker\tau,
```

and the final necessary and sufficient condition follows from the vanishing of a sum of nonnegative integers. □

This decomposition is given as a natural short exact sequence and involves no arbitrary choice of direct sum splitting.
The cancellation map in the six-term sequence of Theorem 16.3 and the local-fiber connecting morphism $\tau$ in the present theorem are distinct maps with different roles.
Note that as a sufficient condition, if every $\Phi_c$ and $\Gamma_e$ is nonempty and connected and every $\Psi_F$ is a singleton, then $\eta$ is an isomorphism of complexes; if in addition $H^1(\Phi_c)=0$ for all $c$, then $\mathscr R=0$ and hence $T$ is an isomorphism. In general, one decides using the necessary and sufficient condition above, including $\tau$.

**Example 16.7 (When only local fibers grow).**
Take the coarse side to be a single point and the fine side to be a triangle with no face, with all edges degenerate.
Support the same single Source on all cells with Law value $0$.
Then $\Phi_c$ is the triangle itself, the pushforward coefficient complex is $P=(\mathbb Q\to0\to0)$, and we have $\mathscr R=\mathbb Q$ and $\tau=0$.
The cokernel of the comparison from the coarse $H^1=0$ to the fine $H^1=\mathbb Q$ matches precisely this local-fiber term $\ker\tau=\mathbb Q$.
For per-Law or per-support diagnostics, apply Construction 16.5 to the visible cells of each label and take the finite direct sum. Because the same primitive correspondence is used in every block, identity with the direct comparison is preserved.

## 16.4 Realization Families and Value Coalescence

Under a fixed set of labels, changing the diagnostic coefficient ring $\Lambda\to\Lambda'$ is simply taking the tensor product of a finite free complex. In particular, if $\Lambda'$ is flat over $\Lambda$, tensoring the short exact sequences of cycles and coboundaries gives $H^n(D)\otimes_\Lambda\Lambda'\cong H^n(D\otimes_\Lambda\Lambda')$.
As an essentially different phenomenon, when the realization itself varies over a parameter family, equality relations among readout values change, producing a reclassification of labels (value coalescence). In this section we construct this family-level diagnostic as a complex of étale sheaves over finite root schemes.

**Construction 16.8 (Primitive regular readouts and root schemes).**
Take an affine chart $B=\mathrm{Spec}\,A$ of the realization family $\mathcal M$ from [Chapter 6](../ch06-families-and-moduli/), and specify a finite set of Sources $S$, a finite index set of readouts $L$, and fixed finite supports $S_\sigma\subseteq S$ satisfying the inclusion $S_\sigma\subseteq S_\tau$ for every face $\tau\subset\sigma$.
Let each $f_{\ell,s}\in A$ be a regular scalar readout generated from a finite expression in primitive operations (concrete examples include coefficients of a polynomial chart, entries in a fixed named basis, or the trace of a finite locally free endomorphism; the trace is invariant under basis change $\mathrm{tr}(P^{-1}MP)=\mathrm{tr}(M)$, while reading off matrix entries retains that chart).

For each cell $\sigma$ and each readout $\ell\in L$, define the finite root scheme

```math
Z_{\sigma,\ell}
 =\mathrm{Spec}\,A[z]\Big/\left(\prod_{s\in S_\sigma}(z-f_{\ell,s})\right),
\qquad p_{\sigma,\ell}:Z_{\sigma,\ell}\to B
```

(for empty support the product is taken to be $1$, yielding the empty scheme).
Because this is a quotient by a monic polynomial (with leading coefficient $1$), $p_{\sigma,\ell}$ is a finite morphism.
For a face inclusion $\tau\subset\sigma$, the support inclusion $S_\sigma\subseteq S_\tau$ implies divisibility of the polynomials, inducing a closed immersion $Z_{\sigma,\ell}\hookrightarrow Z_{\tau,\ell}$.
Pushing forward the restriction of the constant étale sheaf $\underline\Lambda$ of the diagnostic coefficient ring $\Lambda$ (i.e., the sheaf reading locally constant $\Lambda$-valued functions on étale test schemes), set

```math
\mathscr D_B^n=\bigoplus_{\dim\sigma=n,\ell}(p_{\sigma,\ell})_*\underline\Lambda,
```

and define a complex $\mathscr D_B^\bullet$ whose differential is the alternating sum of restrictions to codimension-$1$ faces (both endpoints for edges, and the three edges for faces). In the square of the differential, the same two-step restrictions appear with opposite signs and cancel, so $\mathscr D_B^\bullet$ is a complex of sheaves.

**Theorem 16.9 (Diagnostics over realization families and stalks).**
At any geometric point $\bar b:\mathrm{Spec}\,\Omega\to B$ of Construction 16.8, the stalk $(\mathscr D_B)_{\bar b}$ of the complex is naturally isomorphic to the Law-valued diagnostic complex regenerated by Definition 16.1 from the evaluated values $f_{\ell,s}(\bar b)$ and the same supports.
Moreover, for any morphism $g:B'\to B$, there is a natural isomorphism $g^{-1}\mathscr D_B\cong\mathscr D_{B'}$ compatible with differentials and comparison maps.
Here $g^{-1}$ denotes the inverse image of étale sheaves, which is a distinct operation from tensor pullback as $\mathcal O_B$-modules.

**Proof.**
Applying [Lemma D.1](../appendix-d-finite-roots-and-stalks/) to each finite morphism $p_{\sigma,\ell}$, the stalk at a geometric point $\bar b$ is

```math
((p_{\sigma,\ell})_*\underline\Lambda)_{\bar b}
 \cong\Lambda^{\{f_{\ell,s}(\bar b)\mid s\in S_\sigma\}}.
```

Because repeated roots and nilpotent thickenings do not increase the number of points in the geometric fiber, the right-hand side reads each distinct value exactly once.
The restriction map induced by the closed immersion corresponding to a support inclusion coincides with restriction of functions along the inclusion of value sets.
Reordering the terms of the finite direct sum by labels $(\ell,w)$, the coordinates in degree $n$ are in exact one-to-one correspondence with the "$n$-cells whose support contains the value $w$," and the differential is the same endpoint difference and alternating sum over three edges as in Definition 16.1. This yields a natural isomorphism of complexes.

For a base change $g:B'\to B$, one obtains finite root schemes of the same form with all polynomial coefficients pulled back, and the base-change isomorphism of Lemma D.1 preserves each component and all restriction maps. Hence the claimed isomorphism holds both for the entire complex and for generated comparisons. □

One obtains the same complex by first constructing it over affine space with finitely many readout variables $x_{\ell,s}$ and then pulling back along $x_{\ell,s}\mapsto f_{\ell,s}$.
On the locally closed subscheme obtained by fixing an equivalence partition of readout values—setting differences of values in the same block to $0$ and making differences of values in distinct blocks units—the root polynomial factors into pairwise coprime factors corresponding to distinct roots.
Each factor is a nilpotent thickening of a single section of the base, and the complex is given by reading the same integer incidence matrices with $\Lambda$-coefficients; hence for finite-dimensional field coefficients, the cohomology dimensions are constant on each equivalence partition stratum.

Next, we describe by a Mayer–Vietoris type exact sequence how diagnostic cohomology changes when varying the parameter causes two readout values to coalesce.

**Proposition 16.10 (Exact sequence for value coalescence).**
Let $K_a,K_b$ be the visible sub-cell system blocks corresponding to two values, and suppose that under a parameter change only those two values coalesce.
The visible block after coalescence is the union $U=K_a\cup K_b$; set the intersection to be $I=K_a\cap K_b$.
Restriction to primitive cells yields a short exact sequence of cochain complexes

```math
0\to C^\bullet(U;\Lambda)\xrightarrow{r}
C^\bullet(K_a;\Lambda)\oplus C^\bullet(K_b;\Lambda)
\xrightarrow{\rho}C^\bullet(I;\Lambda)\to0,
```

where $r(x)=(x|_{K_a},x|_{K_b})$ and $\rho(y,z)=y|_I-z|_I$.
Then $H^1(r)$ is an isomorphism if and only if $H^0(\rho)$ is surjective and $H^1(\rho)=0$.

**Proof.**
In each degree, two functions that agree on the intersection $I$ glue uniquely to a single function on the union $U$, so $r$ is injective and $\ker\rho=\mathop{\mathrm{im}}r$.
Furthermore, any function on $I$ has a preimage under $\rho$ obtained by extending it by $0$ on $K_a\setminus I$, so $\rho$ is surjective.
Since restriction maps commute with differentials, the short exact sequence above holds.
The relevant portion of the induced long exact sequence is

```math
H^0(K_a)\oplus H^0(K_b)\xrightarrow{H^0\rho}H^0(I)
\to H^1(U)\xrightarrow{H^1r}H^1(K_a)\oplus H^1(K_b)
\xrightarrow{H^1\rho}H^1(I).
```

By exactness, $H^1(r)$ is injective if and only if $H^0(\rho)$ is surjective, and $H^1(r)$ is surjective if and only if $H^1(\rho)=0$. □

This comparison is given by restriction maps from the post-coalescence block to the two pre-coalescence blocks; rather than assuming a specialization morphism exists automatically between arbitrary realizations, it is a comparison obtained from the union and intersection of fixed supports.
When three or more values coalesce simultaneously, for each cell we take the finite set of blocks containing it and form the alternating complex of all their intersections. Choosing a vertex of the index set gives a contracting homotopy showing that the augmented complex is exact on each cell, yielding a finite Mayer–Vietoris complex using all intersections. Moreover, maps returning to the union via different orders of coalescence are all restrictions to the same cells, so the comparisons commute.

**Example 16.11 (A semantics-preserving family of ledgers and a jump in diagnostics).**
Take the base $B=\mathrm{Spec}\,k[t]$, and on the split ledger $R^2$ define the public quantity $q(x,y)=x$ and the operation $\mathrm{apply}_t(u)(x,y)=(x+u,y+tu)$.
The map $h_t(x,y)=(x,y+tx)$ has inverse $h_t^{-1}(x,y)=(x,y-tx)$ and satisfies $h_t\mathrm{apply}_0=\mathrm{apply}_t h_t$ and $qh_t=q$.
Thus this family admits a semantic isomorphism preserving the public quantity across all parameters $t$.

Now place one Source on each edge of a triangle with no face, supporting each Source at both endpoints of its edge.
Take two readout values to be the primitive constant $0$, and take the third readout value to be the coefficient $t$ of the second component of $\mathrm{apply}$.
- At a geometric point with $t\ne0$, the block for value $0$ is a two-edge path and the block for value $t$ is the remaining single edge, so $H^1=0$ for both.
- At the geometric point $t=0$, the two values coalesce into a single triangular block, and $H^1$ jumps to $\Lambda$.

Because the intersection block $I$ consists of the two endpoints of the two-edge path, a single new cohomology class arises from the cokernel of $H^0(\rho)$ in Proposition 16.10 ($H^0(I)/\mathop{\mathrm{im}}(H^0\rho)$).
Since this readout reads the coefficient of a named coordinate and is not invariant under isomorphisms fixing only the public quantity, it is treated as a diagnostic attached to the chart.

A jump in the opposite direction, where the dimension decreases, can also be computed. Placing both a Source of value $0$ and a Source of value $t$ on each edge of the triangle gives two triangular blocks for $t\ne0$ and one triangular block for $t=0$.
Then the dimension drops from $2$ to $1$, and $H^1(r):\Lambda\to\Lambda^2$ is the diagonal map. The map $H^1(\rho)$, which extracts nonzero differences, represents the information that distinguished the two classes prior to coalescence.

## 16.5 Comparison of Actual Obstructions and Zero-Reflection

So far we have studied the structure and comparisons of diagnostic complexes themselves. In this section we compare the obstruction class determined by mismatches between actual local states and transitions with the cohomology class in the Law-valued diagnostic complex, and we find conditions under which vanishing of the diagnostic class reflects vanishing of the actual obstruction class.

In this section we use a finite simple graph $G$ with no faces.
As a concrete cover, take one whose cover elements are nonempty and connected, whose nonempty double intersections are all connected, whose triple intersections are empty, and whose intersection graph is $G$.
We assume that local identifications of coefficients read the same abelian group constructed below on all intersections. Under this condition, Čech $0$-cochains and $1$-cochains with locally constant coefficients are uniquely represented by coordinates on the vertices and edges of the graph $G$.
We also fix finite sets $S,L$, a reading $q:S\twoheadrightarrow T$ sufficient for the evaluations $\lambda_\ell$, and supports satisfying face inclusion as in Definition 16.1, and set the diagnostic coefficients to $\Lambda=\mathbb Q$.

**Construction 16.12 (Actual operations, relations, and mismatches).**
Let $P=L\times S$ be the set of primitive generators, and specify a relation $\mathcal R\subseteq P\times P$ declaring pairs that represent the same move under actual re-identification.
Define the coefficient group to be the quotient module

```math
M=\mathbb Z^{(P)}/\langle[p]-[p']\mid p\mathcal R p'\rangle.
```

This is a free abelian group with one free generator for each connected component of the relation $\mathcal R$ (indeed, the map sending each generator to the basis element of its connected component and the map sending the basis element of each connected component to the residue class of a chosen representative are independent of the choice of representative—since sums of differences along paths of $\mathcal R$ vanish in the quotient—and are mutually inverse).

Take the local state space on each cover element to be an $M$-torsor, on which generators act concretely by addition of their equivalence classes.
Assign to each oriented intersection edge $e$ an affine transition $x\mapsto x+\xi_e$, and assign the inverse transition to the reversed edge.
Glue the constant torsor sheaves on the cover elements via these transitions (since triple intersections are empty, no additional triple compatibility equation is needed, and since the composite of a transition and its inverse is the identity, a sheaf is defined).

Choose a local state $p_v$ on each cover element $v$, and in a fixed origin presentation compute the **mismatch**

```math
g_e=\xi_e+p_{s(e)}-p_{t(e)}\in M.
```

This mismatch $g$ is determined solely by the actual transitions and local states, without using the diagnostic complex.
Since triple intersections are empty, $g$ is a $1$-cocycle, and its cohomology class $[g]\in H^1(G;M)$ is the **designated actual obstruction**.
Changing local states to $p_v+n_v$ by a vertex correction $n_v\in M$ sends the mismatch to $g-dn$.
Therefore, $[g]=0$ holds if and only if there exists a vertex correction producing local states that satisfy all actual transitions, and the compatible corrected local states glue in the torsor sheaf to give a global state.
Note that in the sign convention $r_{ij}=p_j-p_i$ of [Theorem 12.5](../ch12-deformations-and-obstructions/), transporting to a common presentation gives $r=-g$, and the sign-flip isomorphism on complexes matches the two designated classes, so they decide the same gluing of actual states.

Independently, generate the diagnostic complex $D_q$ from the Law-value evaluation $\lambda:P\to\mathscr L$, $(\ell,s)\mapsto(\ell,\lambda_\ell(s))$, and the same cover and supports.
Assume that the primitive relation $\mathcal R$ preserves labels.
Sending each primitive generator to the basis element of its label defines a group homomorphism $M\to\mathbb Z^{\mathscr L}$; restricting to visible vertices and visible edges and rationalizing yields a cochain map $F:C^\bullet(G;M)\to D_q^\bullet$ commuting with differentials.
We define the **diagnostic class** to be the class of the cocycle obtained by applying this readout map $F$ to the generating expression of the actual mismatch. Tracing its generation therefore gives

```math
\mathrm{diag}(g)=H^1(F)[g]\in H^1(D_q).
```

Changing the origin or local states alters the image only by $dF(n)$, so the same designated class is determined.

The following theorem guarantees that when the relation $\mathcal R$ connects all generators having the same label (relation completeness) and all non-bridge edges are visible, vanishing of the diagnostic class faithfully reflects the existence of an actual integer correction.

**Theorem 16.13 (Zero-reflection of actual obstructions via visible cycles).**
In Construction 16.12, assume that any two generators with the same label are connected by a finite zigzag chain in the relation $\mathcal R$ (relation completeness).
If for every label $a$ the visible subgraph $G_a$ contains all non-bridge edges of $G$, then the following are equivalent:

```math
\mathrm{diag}(g)=0\quad\Longleftrightarrow\quad[g]=0
\quad\Longleftrightarrow\quad
\exists n\in C^0(G;M),\ dn=g.
```

Here a **bridge** is an edge whose removal increases the number of connected components of the graph.
Moreover, from the resulting correction $n$ one can reconstruct actual integer generating operations acting on each local torsor.

**Proof.**
We first identify the coefficient group with the label space. Because the relation $\mathcal R$ preserves labels and connects all generators with the same label by zigzag chains, the map from the connected components of $\mathcal R$ to the set of occurring labels $\mathscr L$ is a bijection.
From the free-basis description in Construction 16.12 we obtain an isomorphism $M\cong\mathbb Z^{\mathscr L}$, which sends each primitive generator to its evaluated label and therefore commutes with reading actual transitions.

Next, assuming $\mathrm{diag}(g)=0$, we construct an integer correction $n$.
Via the above isomorphism, read off the integer components $g_{e,a}\in\mathbb Z$ for each label $a$.
Vanishing of the diagnostic class means that on the visible subgraph $G_a$ there exists a rational potential $b$ satisfying $g_{e,a}=b_{t,a}-b_{s,a}$.
Every edge belonging to a simple cycle of the graph $G$ is a non-bridge edge and is therefore visible in $G_a$ by hypothesis. Hence the oriented sum $\sum g_{e,a}$ along any simple cycle vanishes by telescoping of potential differences.

Now choose a spanning tree and a root in each connected component of $G$, set $n_{v,a}=0$ at the root, and define $n_{v,a}\in\mathbb Z$ at each vertex as the sum of the integers $g_{e,a}$ along the path in the spanning tree.
On every edge of the spanning tree, $(dn)_{e,a}=g_{e,a}$ holds by definition.
Any edge not in the spanning tree forms a single simple cycle together with the path in the spanning tree; since the oriented sum of $g_{e,a}$ around that cycle is $0$, the equality $(dn)_{e,a}=g_{e,a}$ holds on this edge as well.
Thus we have obtained integer corrections $n_{v,a}$ on all edges. Since the label set is finite, the isomorphism $M\cong\mathbb Z^{\mathscr L}$ converts these back into an $M$-valued vertex correction $n\in C^0(G;M)$. Each coefficient is realized as an integer number of applications of primitive generators, and $dn=g$ completely eliminates the actual local state mismatches.

The converse direction is immediate. If an actual correction $n\in C^0(G;M)$ satisfies $dn=g$, then $F(n)$ is a $0$-cochain primitive in the diagnostic complex, and $dF(n)=F(dn)=F(g)$ implies $\mathrm{diag}(g)=0$. □

Note that this proof does not require the entire cohomology space $H^1(D_q)$ to vanish; it tracks only the single designated class $[g]$.
Moreover, visibility of all non-bridge edges is also a necessary condition for zero-reflection to hold for all integer mismatches.
Indeed, if a non-bridge edge $e$ is not visible for a label $a$, then the mismatch having $1$ only in the $a$-coordinate on $e$ has diagnostic class $0$, whereas its sum around a simple cycle containing $e$ is $\pm1$, so the actual obstruction class $[g]$ is nonzero (this mismatch can be concretely generated by $p_v=0$ and the designated transitions $\xi_e$).

**Example 16.14 (Testing the reflection conditions on primitive data).**
Suppose a single label is visible on all three edges of a triangle, $M=\mathbb Z$, and all local states are $0$.
- Taking transition values $(1,0,0)$, the sum around the cycle is $1$, so both the actual obstruction class and the diagnostic class are nonzero.
- Taking transition values $(1,1,-2)$, the cycle sum is $0$, and choosing vertex corrections $(0,1,2)$ eliminates the actual mismatch.
- Making one of the three edges invisible allows us to place the first mismatch $(1,0,0)$ on that invisible edge, so the diagnostic class loses zero-reflection.

Relation completeness is likewise necessary. If two generators $p,p'$ have the same label while the relation $\mathcal R$ is empty, then $M=\mathbb Z^2$.
Taking the mismatch on one edge of the triangle to be $[p]-[p']$ and the mismatches on the remaining two edges to be $0$, the actual cycle class through this non-bridge edge is nonzero in $M$, whereas its image under the readout map $F$ into the label space is $0$. This example shows clearly that equality of labels cannot be casually identified with relations in the coefficient group.

Note that Theorem 16.13 allows $M$-valued corrections at all vertices.
In repair problems imposing fixed substructures or admissible scopes, one must pass to a relative designated obstruction using the image of admissible corrections (for instance, if both endpoints of a single edge are strictly fixed, a nonzero mismatch on that edge cannot be repaired even when $H^1=0$).
To recover all solutions and re-identifications in such problems, one uses the scoped complex, actual correction actions, and correspondences of all comparison morphisms of [Chapter 11](../ch11-ariadne-relative-repairs/).
Likewise, the square-zero lifting obstruction of Chapter 12 is a class built from the coefficients and degrees of a designated deformation problem, and when transferred to a gluing $1$-class as in this section, it preserves its local lifts and coefficient comparisons.

## 16.6 Dual Evaluation and Readout via Finite Hilbert Complexes

Finally, we present two linear-algebraic methods for reading out whether a cohomology class of a diagnostic complex vanishes as concrete numerical values or minimal residuals—perfect pairing (periods) against dual cycles, and Hodge decomposition on a finite Hilbert complex equipped with an inner product—and integrate them with the zero-reflection theorem of the previous section.

**Theorem 16.15 (Perfect pairing and comparison).**
Take a cochain complex $D$ over a field $\Lambda$ that is finite-dimensional in every degree.
Define its dual chain complex by $D^\vee_n=\mathrm{Hom}_\Lambda(D^n,\Lambda)$ with differential $\partial_n=(d^{n-1})^\vee$.
Then the natural evaluation map descends to a perfect pairing

```math
H^n(D)\times H_n(D^\vee)\longrightarrow\Lambda,
\qquad\langle[x],[z]\rangle=z(x).
```

Moreover, for any cochain map $f:D\to D'$, the adjunction relation

```math
\langle H^n(f)x,z'\rangle=\langle x,H_n(f^\vee)z'\rangle
```

holds. Consequently, a designated cohomology class $x\in H^n(D)$ vanishes if and only if its evaluation against every dual cycle $z$ vanishes.

**Proof.**
First we verify that the pairing descends to quotients. A dual cycle $z$ is a linear functional satisfying $\partial_n z=z\circ d^{n-1}=0$, i.e., vanishing on $\mathop{\mathrm{im}}d^{n-1}$, so changing the representative of a cocycle $x$ does not change $z(x)$. Conversely, a dual boundary has the form $\lambda\circ d^n$, which vanishes on every cocycle $x\in\ker d^n$, so the pairing is independent of the dual representative as well.

Next we show perfection (the isomorphism $H_n(D^\vee)\cong\mathrm{Hom}_\Lambda(H^n(D),\Lambda)$). Set $Z^n=\ker d^n$ and $B^n=\mathop{\mathrm{im}}d^{n-1}$.
Pull back any linear functional on the quotient space $Z^n/B^n$ to $Z^n$, and extend a basis of $Z^n$ to a basis of $D^n$ to obtain a linear functional on all of $D^n$. Because this extension vanishes on $B^n$, it is a dual cycle.
The difference of two extensions vanishes on $Z^n$ and therefore factors through the isomorphism $D^n/Z^n\cong\mathop{\mathrm{im}}d^n$. Extending the resulting linear functional on $\mathop{\mathrm{im}}d^n\subseteq D^{n+1}$ to all of $D^{n+1}$ expresses the difference as $\lambda\circ d^n=\partial_{n+1}\lambda$.
Hence the natural map $H_n(D^\vee)\to\mathrm{Hom}_\Lambda(H^n(D),\Lambda)$ is bijective, and by finite-dimensionality the pairing is nondegenerate on both sides (perfect).

The comparison formula is directly the identity $z'(f(x))=(z'\circ f)(x)$, which is preserved upon passing to quotients. For any nonzero class, extending it to a basis and taking its coordinate functional yields a nonzero evaluation. □

We may call this dual evaluation on the same diagnostic complex a **period**.
For a small chosen set of cycles alone to decide the vanishing of cohomology classes, it is necessary and sufficient that their homology classes span the dual space $H_n(D^\vee)$.
For example, if $H^1(D)=\Lambda^2$ and one reads only the first coordinate, the nonzero class $(0,1)$ cannot be detected. Separation of nonzero classes does not follow merely from the existence of an arbitrary evaluation map.

Next, we introduce an inner product over the real or complex numbers to associate to each cohomology class a unique minimal-norm representative (its harmonic representative).

**Theorem 16.16 (Hodge decomposition, harmonic representatives, and minimal residuals).**
Let $\Lambda=\mathbb R$ or $\mathbb C$, and take a cochain complex $(D,d)$ over $\Lambda$ ($d^nd^{n-1}=0$) that is finite-dimensional in every degree.
Equip each $D^n$ with a positive-definite inner product (a Hermitian inner product when $\Lambda=\mathbb C$). Defining the adjoints of the differentials and the Laplacian by

```math
\Delta_n=d^{n-1}(d^{n-1})^*+(d^n)^*d^n,\qquad
\mathcal H^n=\ker\Delta_n,
```

we obtain an orthogonal decomposition

```math
D^n=\mathop{\mathrm{im}}d^{n-1}\ \mathbin{\perp}\
\mathcal H^n\ \mathbin{\perp}\ \mathop{\mathrm{im}}(d^n)^*,
```

and every cohomology class has a unique harmonic representative (an element of $\mathcal H^n$).
Furthermore, letting $h(g)$ denote the orthogonal projection of a cocycle $g\in\ker d^n$ onto the harmonic space $\mathcal H^n$, the minimal residual identity

```math
\min_{c\in D^{n-1}}\|g-dc\|=\|h(g)\|
```

holds.

**Proof.**
From the definition of the adjoint, $\langle\Delta_nx,x\rangle=\|(d^{n-1})^*x\|^2+\|d^nx\|^2$, so positive-definiteness of the inner product yields $\mathcal H^n=\ker d^n\cap\ker(d^{n-1})^*$.
The complex condition $d^nd^{n-1}=0$ implies that the two images $\mathop{\mathrm{im}}d^{n-1}$ and $\mathop{\mathrm{im}}(d^n)^*$ are mutually orthogonal, and the orthogonal complement of their sum is precisely $\ker(d^{n-1})^*\cap\ker d^n=\mathcal H^n$. By finite-dimensionality, taking orthogonal complements yields the claimed orthogonal direct sum decomposition of the whole space.

Write any cocycle $g\in\ker d^n$ according to this decomposition, with third component $(d^n)^*w$. Since $d^n$ annihilates the first two components, $d^n(d^n)^*w=d^ng=0$. Taking the inner product with $w$ gives $\|(d^n)^*w\|^2=0$, so the third component is $0$.
Thus we can decompose $g=dc_0+h(g)$, with the coboundary component $dc_0$ and harmonic component $h(g)$ uniquely determined. Any exact harmonic element is orthogonal to itself and hence $0$, so the natural map $\mathcal H^n\to H^n(D)$ is an isomorphism.
Finally, for any $c\in D^{n-1}$, orthogonality gives

```math
\|g-dc\|^2=\|h(g)\|^2+\|d(c_0-c)\|^2,
```

so the minimum $\|h(g)\|$ is attained at $c=c_0$. □

We now apply Theorems 16.13, 16.15, and 16.16 together to generated diagnostic complexes and actual correction problems.

**Corollary 16.16a (Application to generated diagnostics, actual comparisons, and actual corrections).**
The perfect pairing and comparison formula of Theorem 16.15 apply directly to the diagnostic complex $D_{q,\Lambda}$ over a field $\Lambda$ built from the finite data of Definition 16.1 and to the cochain map $F_m:D_{q_c,\Lambda}\to D_{q_f,\Lambda}$ built from Proposition 16.2.
Furthermore, when $\Lambda=\mathbb R,\mathbb C$, choosing an inner product on the cell coordinates allows Theorem 16.16 to be applied as well.

In what follows, let $\Lambda=\mathbb R$ or $\mathbb C$. Take the actual mismatch $g\in C^1(G;M)$ and the cochain map $F:C^\bullet(G;M)\to D_{q,\mathbb Q}$ from Construction 16.12, and let $F_\Lambda$ denote the map sending values of $F$ into $D_{q,\Lambda}=D_{q,\mathbb Q}\otimes_{\mathbb Q}\Lambda$.
Then for every integer correction $n\in C^0(G;M)$,

```math
F_\Lambda(dn)=d^0F_\Lambda(n),\qquad
\|h(F_\Lambda g)\|\leq\|F_\Lambda(g-dn)\|
```

holds. Moreover, under the hypotheses of relation completeness and visibility of all non-bridge edges in Theorem 16.13, the following five conditions are all equivalent:

```math
\begin{aligned}
\|h(F_\Lambda g)\|=0
&\quad\Longleftrightarrow\quad
 \langle\mathrm{diag}_\Lambda(g),z\rangle=0
 \quad\text{for all }z\in Z_1(D_{q,\Lambda}^\vee)\\
&\quad\Longleftrightarrow\quad\mathrm{diag}_{\mathbb Q}(g)=0
 \quad\Longleftrightarrow\quad[g]=0
 \quad\Longleftrightarrow\quad
 \exists n\in C^0(G;M),\ dn=g.
\end{aligned}
```

**Proof.**
Because it is constructed from finite Sources and a finite cell system, each degree of the complex $D_{q,\Lambda}$ is a finite-dimensional vector space with basis given by the finitely many labeled cells.
The differentials are the same integer incidence matrices, and $F_m$ is the matrix consisting of evaluation on mapped cells and $0$ on degenerate cells.
Hence sending the integer identities of Proposition 16.2 to $\Lambda$ yields $dF_m=F_md$, and the dual map of Theorem 16.15 is given by the transpose of this concrete matrix. This identifies the generated comparison with the comparison formula for the pairing. Likewise, once inner products are chosen, the adjoint is the inner-product adjoint of the same matrix, and the adjoint of the differential commutation identity also holds.

Since the homomorphism sending the coefficient group $M$ to labels and restriction to visible edges commute with endpoint differences, extending scalars in $F(dn)=dF(n)$ from Construction 16.12 gives $F_\Lambda(dn)=d^0F_\Lambda(n)$.
Because $F_\Lambda g$ is a cocycle, substituting $c=F_\Lambda(n)$ into the minimal residual identity of Theorem 16.16 yields the lower bound $\|h(F_\Lambda g)\|\leq\|F_\Lambda(g-dn)\|$ (note that this lower bound is the minimum over all diagnostic $0$-cochains; one cannot conclude from minimality alone that a minimizing $0$-cochain lies in the image of actual integer corrections).

Finally we verify the equivalence of the five conditions. Because the field extension $\mathbb Q\hookrightarrow\Lambda$ is flat, kernels and images of finite matrices commute with extension of scalars, giving $H^1(D_{q,\Lambda})\cong H^1(D_{q,\mathbb Q})\otimes_{\mathbb Q}\Lambda$.
Choosing a basis shows that the canonical map $x\mapsto x\otimes1$ is injective, so $\mathrm{diag}_\Lambda(g)=0$ reflects the designated rational class $\mathrm{diag}_{\mathbb Q}(g)=0$.
The equivalence between vanishing of the harmonic representative and vanishing of the cohomology class follows from Theorem 16.16, and the equivalence with vanishing of all periods follows from Theorem 16.15.
The remaining two equivalences are precisely Theorem 16.13, whose spanning-tree construction explicitly produces an integer correction $n$ and transports it back to the action of primitive generating operations. Thus all five conditions for the same actual mismatch are equivalent. □

**Readout on the same triangle.**
With the three oriented edges of Example 16.14 and the standard inner product, $d(c_0,c_1,c_2)=(c_1-c_0,c_2-c_1,c_0-c_2)$.
The period against the dual cycle $z=(1,1,1)$ is $g_1+g_2+g_3$, and the harmonic projection and its norm are computed as

```math
h(g)=\frac{g_1+g_2+g_3}{3}(1,1,1),\qquad
\|h(g)\|=\frac{|g_1+g_2+g_3|}{\sqrt3}.
```

For $g=(1,0,0)$, the period is $1$ and the minimal residual is $1/\sqrt3$.
On the other hand, for $g=(1,1,-2)$, both vanish and the same actual integer correction is recovered.
Here minimization over the real or complex numbers is itself a statement about all corrections with those coefficients; the reason an integer correction is recovered in this example is that we use it together with the spanning-tree integer reconstruction of Theorem 16.13.

Note that if a comparison map is a unitary isomorphism of complexes in every degree, taking adjoints of the differential commutation identity shows that it also commutes with the Laplacian and with harmonic projection.
However, this conclusion fails for general cochain isomorphisms. For example, taking $D^0=\mathbb R$, $D^1=\mathbb R^2$, $d(c)=(c,0)$ with the standard inner product, and setting $F^0=1$, $F^1(x,y)=(x+y,y)$, the map $F$ is an isomorphism of complexes, yet it sends the harmonic element $(0,1)$ to the non-harmonic element $(1,1)$.
Thus, while transport of cohomology classes holds independently of inner products by Theorem 16.15, transport of harmonic representatives themselves must be handled with compatibility conditions involving the inner product.

From this chapter to Chapter 20, we pass on the diagnostic map, its kernel, and the dual evaluations separating designated classes.
To the repair equations of Chapter 21, we pass on the same primitive mismatches, the differential image of admissible corrections, and the designated obstructions together with their readouts. The Hodge presentation provides one method of reading out this designated class under a chosen real or complex inner product.

**Problem 16.17.**
For covers with faces and nontrivial coefficient transport, find zero-reflection conditions that preserve the coefficients built from primitive relations, the actual mismatches, and the comparison to visible cells. For finite free integer coefficients and a designated integer comparison, Construction 16.28 and Theorem 16.29 in Section 16.12 give a finite criterion including torsion. Find conditions extending this criterion to general relation coefficients or infinite cell systems.

**Problem 16.18 (Conditions for recovering full repairs from diagnostic comparisons).**
For the repair groupoid of Chapter 11 with fixed substructures and admissible scopes, find conditions for recovering all objects and all re-identifications from a diagnostic comparison. Beyond zero-reflection of the designated obstruction class, what conditions on kernels and morphisms are required? Construction 11.20 generates from primitive operations a map $F_S:C_S\to C'_S$ between repair complexes, and Theorems 11.21–11.22 give necessary and sufficient conditions for the fiber over a designated repair and for recovery across all defects under this comparison. What remains is to find conditions for constructing from primitive data a comparison to the Law-valued diagnostic complex $D_q$ preserving re-identifications, corrections, defects, and admissible scopes, and connecting it to those criteria. Since the comparison in Section 16.5 places corrections in degree $0$, it is treated separately from comparisons that include the re-identification degree.

**Problem 16.19 (Diagnostics on realization quotients).**
Find conditions for constructing finite-root-scheme diagnostics on the quotient stack that forgets generators and chart comparisons. Theorem 16.32 in Section 16.13 constructs descent for invariant scalar readouts and spectral diagnostics of equivariant primitive endomorphisms. Basis-dependent components can be read by retaining frames or designated vectors and covectors. More generally, for readouts that also transport their codomain, find conditions for constructing root comparisons, face restrictions, and descent of diagnostics from codomain isomorphisms and their composition conditions.

## 16.7 Lifting a Designated Correction Directly

When a single correction is designated in the comparison target, the question arises whether—in addition to the vanishing of the original obstruction—that specific correction value itself can be realized. The mapping cone of Section 16.2 retains this additional condition as well.

**Theorem 16.20 (Designated corrections, full solution set, and residuals).**
Take arbitrary nonnegatively graded complexes of abelian groups $C,D$ and a cochain map $F:C\to D$. Suppose $z\in Z^1(C)$ and $b\in D^0$ satisfy $d_Db=F^1z$. Place zero in negative degrees and form the mapping cone with the same sign convention as in Section 16.2. Then

```math
\{a\in C^0:d_Ca=z,\ F^0a=b\}\ne\varnothing
\iff [(b,-z)]=0\in H^0(\mathrm{Cone}(F)).
```

When nonempty, this solution set is a torsor under $\ker H^0(F)$. Moreover, once a single unconstrained solution $a_0$ satisfying $d_Ca_0=z$ is obtained,

```math
r(b,z)=[b-F^0a_0]\in\mathop{\mathrm{coker}}H^0(F)
```

is independent of the choice of $a_0$, and the vanishing of this residual is equivalent to the liftability of the designated correction. The injection $\mathop{\mathrm{coker}}H^0(F)\hookrightarrow H^0(\mathrm{Cone}(F))$ of Section 16.2 sends $r(b,z)$ to $[(b,-z)]$.

**Proof.**
We have $d(b,-z)=(d_Db-Fz,d_Cz)=0$. Because negative degrees are zero, $\mathrm{Cone}(F)^{-1}=C^0$, and the differential of an element $a$ therein is $(F^0a,-d_Ca)$. Hence vanishing of the designated class is literally the two displayed equalities. The difference of two solutions lies in $\ker d_C^0\cap\ker F^0$, and conversely adding any element of that group yields another solution. For nonnegatively graded complexes $H^0=\ker d^0$, so this group equals $\ker H^0(F)$ and acts freely and transitively.

Since $d_D(b-Fa_0)=Fz-Fz=0$, the residual represents an element of $H^0(D)$. Using another solution $a_1$ changes it by $F(a_1-a_0)$ with $a_1-a_0\in H^0(C)$, leaving its class in the cokernel unchanged. If the residual vanishes, pick $c\in H^0(C)$ with $b-Fa_0=Fc$; then $a_0+c$ is a designated solution. The converse follows from the same equation. Finally, $(b,-z)-d(0,a_0)=(b-Fa_0,0)$. □

**Example 16.21 (Half-integer designated values and torsion).**
For a single edge $0\to1$, set $C^0=\mathbb Z^2,C^1=\mathbb Z$ with $d(a_0,a_1)=a_1-a_0$, let $D$ be the rational-coefficient version of the same formula, and let $F$ be the inclusion. Then $z=0$ and $b=(1/2,1/2)$ are compatible, yet there is no integer designated solution. The residual obtained from the ordinary solution $a_0=(0,0)$ is $[1/2]$ in $\mathop{\mathrm{coker}}H^0(F)=\mathbb Q/\mathbb Z$.

On the same edge, change the coefficients on both sides to $\mathbb Z/4$ and the comparison to $F(x)=2x$. For $z=0,b=(2,2)$, there are two designated solutions, $(1,1)$ and $(3,3)$, on which $\ker H^0(F)\simeq\mathbb Z/2$ acts simply transitively. On the other hand, designating $b=(1,1)$ for the same comparison yields a nonzero residual in the cokernel $\mathbb Z/2$, so no designated solution exists. There is no need to add freeness or torsion-freeness to the hypotheses of the theorem.

When applying this to Construction 16.12, set $z=g$ for the actual mismatch and update local states to $p_v+a_v$ using a solution $a$ from this theorem. On each edge we have $g'_e=\xi_e+(p_{s(e)}+a_{s(e)})-(p_{t(e)}+a_{t(e)})=g_e-(d_Ca)_e=0$, and the same correction strictly realizes the designated diagnostic correction via $F^0a=b$. Even when an ordinary solution $a_0$ has been obtained by zero-reflection, the discrepancy from the designated value is decided anew by the residual above.

In the repairs of Chapter 11, re-identifications, corrections, and defects sit in degrees $0,1,2$, respectively. The fiber over a designated repair and the comparison of all repairs and all re-identifications in that setting are given in [Theorems 11.21–11.22](../ch11-ariadne-relative-repairs/). There, $H^1,H^0,H^{-1}$ of the same mapping cone describe in order the existence, isomorphism classes, and automorphisms of lifts to the designated target.

## 16.8 Support-Compatible Changes of Presentation

For a cell system as in Definition 16.1, write the sub-cell system selected by any $A\subseteq T$ as

```math
K[A]=\{\sigma\in K\mid T_\sigma\cap A\ne\varnothing\},\qquad
C_n(K[A];\Lambda)=\Lambda^{(K[A]_n)}.
```

By face inclusion of supports, $\partial$ preserves this module. Setting $A_a=\bar\lambda_\ell^{-1}(w)$ for the value set of a label $a=(\ell,w)$, the $a$-component of the Law-valued complex is $C_\bullet(K[A_a];\Lambda)^\vee$, and the component further restricted to a support $A$ is built from $K[A\cap A_a]$. Consequently, if we construct chain maps and chain homotopies defined by the same formulas for every support subset, they apply simultaneously to all Law components.

In what follows we use cell systems with general face-monotone supports as in Definition 16.1, namely $T_\sigma\subseteq T_\tau$ whenever $\tau$ is a face of $\sigma$. Supports of added cells are specified directly by the equations below, while incidences and supports of old cells are preserved except where explicitly stated. Write the three edges of a face as $e_0=e_{01},e_1=e_{02},e_2=e_{12}$ with signs $\epsilon_0=1,\epsilon_1=-1,\epsilon_2=1$. Give new cells names distinct from existing cells, and give distinct occurrences distinct names. Below, $v=w$ is permitted.

**Definition of triangle addition.** For an edge $e:v\to w$, add a new vertex $v'$, edges $c:v\to v'$, $b:v'\to w$, and a face $f=(c,e,b)$, keeping all old cells. Set the supports to

```math
T_{v'}=T_c=T_v,\qquad T_b=T_f=T_e.
```

By $T_e\subseteq T_v\cap T_w$, these form a face-monotone support.

**Definition of edge subdivision and retriangulation.** Remove an edge $e:v\to w$, and place a new vertex $v'$ and edges $c:v\to v',b:v'\to w$. Let the occurrence set be

```math
O_e=\{(F,i)\in K_2\times\{0,1,2\}\mid e_i(F)=e\}.
```

For each $o=(F,i)\in O_e$, add an edge $d_o:v\to w$ and a face $t_o=(c,d_o,b)$. Retaining the name of each old face $F$, write $F^\circ$ (the central face) for the face obtained by replacing only each occurrence of $e$ among its three edges by the corresponding $d_{F,i}$. Old faces in which $e$ does not appear are unchanged and denoted $F^\circ=F$. Set the supports to

```math
T_{v'}=T_c=T_v,\qquad T_b=T_{d_o}=T_{t_o}=T_e,\qquad
T_{F^\circ}=T_F.
```

The support of a central face satisfies $T_F\subseteq T_e=T_{d_o}$ at each occurrence, and the remaining face inclusions follow from the original inclusions and the displayed equalities. Even when the same edge appears multiple times in the same face, we keep a separate $d_{F,i},t_{F,i}$ for each position.

**Inverse pattern and reconstruction for triangle addition.** Let $N$ be an input cell system, and specify vertices $v,v',w$, pairwise distinct edges $e,c,b$, and a face $f$. Require $v'\notin\{v,w\}$, orientations $e:v\to w,c:v\to v',b:v'\to w$, three edges $f=(c,e,b)$, and the support equalities

```math
T_{v'}=T_c=T_v,\qquad T_b=T_f=T_e.
```

Furthermore, specify all incidences for every edge $a$, face $F$, and position $i\in\{0,1,2\}$ by the following necessary and sufficient conditions:

```math
\begin{aligned}
s(a)=v'\ \text{or}\ t(a)=v'
 &\iff a=c\ \text{or}\ a=b,\\
e_i(F)=c&\iff F=f\ \text{and}\ i=0,\\
e_i(F)=b&\iff F=f\ \text{and}\ i=2.
\end{aligned}
```

From this table, delete the vertex $v'$, edges $c,b$, and face $f$, and reconstruct $K$ using the supports, endpoints, and three edges of the remaining cells as they stand. By the full incidence conditions, no endpoint of a remaining edge and no edge of a remaining face is deleted. Performing triangle addition on the retained edge $e$ with added names $v',c,b,f$ reconstructs the original $N$.

**Inverse pattern and reconstruction for edge subdivision.** In an input $N$, specify vertices $v,v',w$, edges $c,b$, a finite index set $O$, and for each $o\in O$ an edge $d_o$, a face $t_o$, and a central face with position $(F_o,i_o)\in N_2\times\{0,1,2\}$. Require $v'\notin\{v,w\}$, that $c,b,(d_o)_{o\in O}$ are pairwise distinct, and that $t_o$ are distinct for distinct $o$. Orientations and three edges are

```math
c:v\to v',\qquad b:v'\to w,\qquad d_o:v\to w,
\qquad t_o=(c,d_o,b),
```

and for supports we require

```math
T_{v'}=T_c=T_v,\qquad T_{d_o}=T_{t_o}=T_b.
```

Also require $F_o\ne t_{o'}$ for all $o,o'\in O$. For every edge $a$, face $F$, position $i$, and index $o$, specify all incidences by

```math
\begin{aligned}
s(a)=v'\ \text{or}\ t(a)=v'
 &\iff a=c\ \text{or}\ a=b,\\
e_i(F)=c&\iff \exists o'\in O:\ F=t_{o'}\ \text{and}\ i=0,\\
e_i(F)=b&\iff \exists o'\in O:\ F=t_{o'}\ \text{and}\ i=2,\\
e_i(F)=d_o&\iff
 (F=t_o\ \text{and}\ i=1)\ \text{or}\ (F=F_o\ \text{and}\ i=i_o).
\end{aligned}
```

The central face $F_o$ may coincide for different $o$, but by the last equivalence and the distinctness of the $d_o$, the position pairs $(F_o,i_o)$ are pairwise distinct.

The old input $K$ is constructed by the following operation: delete $v'$, edges $c,b,d_o$, and faces $t_o$, and place a single new edge $e:v\to w$ distinct from the remaining edges with support $T_e=T_b$. Among the three edges of each remaining face, replace every occurrence of $d_o$ by $e$ and keep all other edges. Keep the supports of all remaining vertices, edges, and faces unchanged from $N$. Thus, upon re-expansion, the central face satisfies $T_{F^\circ}=T_F$. By the endpoint and full incidence conditions, all incidences are well-defined, and $T_b\subseteq T_{v'}\cap T_w=T_v\cap T_w$ together with $T_{F_o}\subseteq T_{d_o}=T_e$ on each central face ensures that the support is face-monotone.

All occurrences of the reconstructed $e$ are enumerated bijectively by $o\mapsto(F_o,i_o)$. Indeed, the first term on the right-hand side of the last equivalence refers to a deleted face, so the only remaining occurrences of $d_o$ are given by the second term. Conversely, any position where $e$ was inserted during reconstruction previously held one of the distinct $d_o$. Hence the occurrence set of re-subdivision is in bijection with $O$, and naming the added cells $d_o,t_o$ reconstructs the entire original cell table $N$ including supports. The case $O=\varnothing$ is the inverse of subdividing an edge not incident to any face. Neither inverse pattern takes the original $K$ or a presentation isomorphism as input; both construct them from the designated cells and full incidence conditions.

**Theorem 16.22 (Support-preserving elementary moves).**
Take as elementary moves the triangle addition, edge subdivision and retriangulation, and reconstructions via their respective inverse patterns defined immediately above. Any cell systems $K,K'$ connected by an elementary move admit, for any commutative coefficient ring $\Lambda$ and any $A\subseteq T$, an explicit chain homotopy equivalence $C_\bullet(K[A];\Lambda)\simeq C_\bullet(K'[A];\Lambda)$. This equivalence is natural with respect to inclusions of support subsets $A$ and preserves the cohomology of every Law-valued component in all degrees.

**Proof.**
We construct chain maps $r:C_\bullet(K')\to C_\bullet(K)$, $s:C_\bullet(K)\to C_\bullet(K')$, and a degree-$+1$ map $h$, and check on the basis the identities

**Equation (16.22a)**

```math
rs=1,\qquad 1-sr=\partial h+h\partial.
```

A sufficient condition for basis formulas with supports to restrict to every $K[A]$ is that the support of every image cell appearing with nonzero coefficient contains the support of the source cell.

**Triangle addition.**
Let $s$ be the inclusion of old cells, let $r$ be the identity on old cells with $r(v')=v$, $r(c)=0$, $r(b)=e$, $r(f)=0$, and set $h_0(v')=c$, $h_1(b)=f$, and $h=0$ on all remaining basis elements. By $r\partial f=0-e+e=0$ and the endpoint equations, $r,s$ are chain maps. On the new cells, Equation (16.22a) reads

```math
\begin{aligned}
v'-v&=\partial c,\\
c&=h_0(v'-v),\\
b-e&=\partial f+h_0(w-v'),\\
f&=h_1(c-e+b),
\end{aligned}
```

while both sides vanish on old cells. The relations $T_{v'}=T_c$, $T_b=T_f$, and $T_e\subseteq T_v$ supply the support conditions for each map. Even if $T_e\cap A=\varnothing$, the selected new cells are either just the pair $v',c$ or none at all, and the same identities hold.

**Edge subdivision and retriangulation.** Define the maps by

```math
\begin{aligned}
&r(v')=v,\quad r(c)=0,\quad r(b)=r(d_o)=e,\quad
  r(t_o)=0,\quad r(F^\circ)=F,\\
&s(e)=c+b,\qquad
  s(F)=F^\circ+\sum_{i:e_i(F)=e}\epsilon_i t_{F,i},\\
&h_0(v')=c,\qquad h_1(d_o)=-t_o,
\end{aligned}
```

with $r,s$ equal to the identity on all other old vertices and old edges, and $h$ equal to zero on all basis elements not displayed; in particular, $h_1(b)=0$. Substituting $\partial t_o=c-d_o+b$ into $\partial s(F)$ cancels every $d_o$ and replaces each occurrence of $e$ by $c+b$, so $\partial s=s\partial$. The chain map condition for $r$ likewise follows from $r\partial t_o=0-e+e=0$ and the three edges of each central face. Moreover,

```math
\begin{aligned}
(1-sr)b&=-c=h_0(w-v'),\\
(1-sr)d_o&=d_o-c-b=-\partial t_o,\\
(1-sr)F^\circ&=-\sum_{i:e_i(F)=e}\epsilon_i t_{F,i}
              =h_1\partial F^\circ,\\
(1-sr)t_o&=t_o=h_1(c-d_o+b),
\end{aligned}
```

while $v',c$ use the same computation as in triangle addition. This verifies Equation (16.22a) on every basis element. For the added faces in $s(F)$ we have $T_F\subseteq T_e=T_{t_o}$, for $h_1(d_o)$ we have $T_{d_o}=T_{t_o}$, and the remaining support conditions follow from the displayed equalities. The computation is identical in the presence of loops or repeated occurrences, and $O_e=\varnothing$ recovers ordinary subdivision of an edge not incident to any face.

**Inverse contractions.** Expanding the $K$ obtained by reconstruction prior to the theorem yields an isomorphism with the input $N$ preserving names, incidences, and supports. We use the above $r,s,h$ through this constructed isomorphism.

Since all basis formulas above preserve support inclusions, they restrict to any $A$ and to every Law component. Taking duals, the primitive contraction cochain comparisons $r^*$ and $s^*$ are homotopy inverses of each other. When composing two contractions, setting $r=r_1r_2$, $s=s_2s_1$, and $h=h_2+s_2h_1r_2$ preserves Equation (16.22a), so the conclusion holds for any finite sequence.

Furthermore, for a refinement $\rho:T_f\twoheadrightarrow T_c$ of sufficient readings using the same cell names and incidences with $T_\sigma^f=\rho^{-1}T_\sigma^c$, the conditions $T_\sigma^c\cap A\ne\varnothing$ and $T_\sigma^f\cap\rho^{-1}A\ne\varnothing$ are equivalent. Thus the identity correspondence on cell names gives an isomorphism of every support complex, compatible with each label via the descent formula for Law values. The same conclusion holds for any finite composition of such reading changes and elementary moves. □

**Example 16.23 (Duplicating a face increases second cohomology).**
Add a differently named face $\widehat F$ having the same three edges and support as a face $F$. The contraction $r$ sends $r(\widehat F)=F$ and is the identity on old cells. In any support component where $F$ is selected, the differential of the new basis element $\widehat F-F$ vanishes, so

```math
C_\bullet(K')\cong C_\bullet(K)\oplus\Lambda[2],\qquad
r=(1,0).
```

Consequently, $r^*$ is an isomorphism on $H^0,H^1$ and injective on $H^2$ with cokernel $\Lambda$. The map reading this cokernel is $z(\widehat F)-z(F)$ on $2$-cochains $z$. If $F$ is not selected, no new component appears. Concretely, a triangle consisting of three vertices, three edges, and one face with full support has $H^1=H^2=0$, and duplicating the face yields $H^1=0,H^2=\Lambda$. Hence one cannot conclude a homotopy equivalence in all degrees from an isomorphism in degree-$1$ comparison.

## 16.9 Gluing Two Regions via Actual Cell Intersections

Over a field $\Lambda$, write the comparison of Proposition 16.2 as $u:C_c\to C_f$. For subsets $A,B\subseteq T_c$ of the coarse support, select cells using $A,B$ on the coarse side and their preimages under $\rho$ on the fine side. For each $s=c,f$, set $K_{s,U}=K_{s,A}\cup K_{s,B}$ and $K_{s,I}=K_{s,A}\cap K_{s,B}$. Here $I$ is the actual intersection of selected cells. Because a cell whose support meets $A$ and $B$ at different points also lies in $I$, this may differ from the sub-cell system consisting only of cells meeting $A\cap B$.

Write $C_{s,X}=C_\bullet(K_{s,X};\Lambda)^\vee$. Restriction and difference restriction give a short exact sequence of complexes

**Equation (16.24a)**

```math
0\longrightarrow C_{s,U}
 \xrightarrow{i_s} C_{s,A}\oplus C_{s,B}
 \xrightarrow{r_s}C_{s,I}\longrightarrow0,
\qquad
r_s(x,y)=x|_I-y|_I.
```

Indeed, a function on $U$ glues uniquely from two functions agreeing on the intersection, and extending a function on $I$ by zero to $A$ degree by degree while taking zero on the $B$ side shows surjectivity of $r_s$. This zero extension is a degreewise linear section. Commutativity of the restriction maps with differentials follows from closure of the selected cell systems under faces.

The primitive comparison restricts to all of $U,A,B,I$. In particular, transporting the two support witnesses of a fine cell in $I$ separately along $\rho$ shows that its nondegenerate coarse image lies in both coarse regions. Checking evaluation on nondegenerate cells and zero on degenerate cells shows that these comparisons commute with Equation (16.24a).

**Theorem 16.24 (Mayer–Vietoris sequence and comparison).**
Associated to Equation (16.24a) constructed from primitive cells, there is a long exact sequence commuting with the comparison $u$:

**Equation (16.24b)**

```math
\cdots\to H^n(C_{s,A})\oplus H^n(C_{s,B})
 \xrightarrow{r_s^n}H^n(C_{s,I})
 \xrightarrow{\delta_s}H^{n+1}(C_{s,U})
 \to H^{n+1}(C_{s,A})\oplus H^{n+1}(C_{s,B})\to\cdots,
```

where $r_s^n$ is the map induced by difference restriction. Moreover, for the comparison cones $\mathop{\mathrm{Cone}}\nolimits (u_X)$ over the same regions, applying each map of Equation (16.24a) to both coordinates yields a short exact sequence and a long exact sequence.

**Proof.** Lifting a cocycle $z$ on the intersection along difference restriction to a pair $(x,y)$, we have $(dx,dy)$ in the kernel of difference restriction. Hence it glues to a unique cocycle $w$ on $U$, and we set $\delta_s[z]=[w]$. Changing the lift alters $(x,y)$ by a term of the form $i_s(a)$, changing $w$ only by $da$, while changing the representative $z$ by $dz'$ can be absorbed by lifting $z'$ and adding its differential. Thus the class is independent of choices.

If $\delta_s[z]=0$, write $w=da$ and subtract $i_s(a)$ from the lift to obtain a cocycle, showing $[z]$ lies in the image of difference restriction. If a cocycle $w$ on $U$ is a coboundary on both regions, choosing primitives $x,y$ yields a cocycle $x|_I-y|_I$ whose connecting image is $[w]$. Finally, if the difference restriction of a pair of cocycles $(x,y)$ is a coboundary $dz'$, subtracting the differential of a lift of $z'$ makes the difference restriction strictly zero, so the pair glues to $U$. This proves exactness at all three types of spots in the sequence. Transporting the same lifts by the comparison shows that the connecting morphisms also commute.

In degree $n$, the cone is $C_f^n\oplus C_c^{n+1}$ with differential $(y,x)\mapsto(d_fy+u(x),-d_cx)$. Short exactness in both coordinates together with the comparison squares gives the short exact sequence of cones, to which the same lifting argument applies. □

Even when the local degree-$1$ comparisons are isomorphisms, both degree $0$ and degree $1$ on the intersection contribute to the global comparison. We separate these contributions as follows.

**Theorem 16.25 (Necessary and sufficient condition for global degree-$1$ comparison).**
Write $T_X=H^1(u_X)$ and assume that $T_A,T_B$ are isomorphisms. From Equation (16.24b), define

```math
Q_s=\mathop{\mathrm{coker}}\nolimits r_s^0,\qquad
P_s=\ker r_s^1,\qquad
q:Q_c\longrightarrow Q_f,\quad q[z]=[H^0(u_I)z],
```

and set

```math
Z=\mathop{\mathrm{im}}\nolimits r_c^1\cap\ker H^1(u_I).
```

Here $Q_s,q,Z$ are local notation within this theorem: $q$ denotes the map between cokernels of degree-$0$ difference restriction, and $Z$ denotes a subspace of degree-$1$ cohomology on the intersection. The readings of Proposition 16.2 continue to be written $q_c,q_f$. Then there are a natural isomorphism and a natural short exact sequence

**Equation (16.25a)**

```math
\ker T_U\cong\ker q,\qquad
0\longrightarrow\mathop{\mathrm{coker}}\nolimits q
 \longrightarrow\mathop{\mathrm{coker}}\nolimits T_U
 \longrightarrow Z\longrightarrow0.
```

Consequently, $T_U$ is an isomorphism if and only if $q$ is an isomorphism and $Z=0$. In particular, for finite-dimensional spaces the defect is

```math
J(T_U)=\bigl(\dim\ker q,
             \dim\mathop{\mathrm{coker}}\nolimits q+\dim Z\bigr).
```

**Proof.** From the long exact sequence we obtain on each side a natural short exact sequence

```math
0\to Q_s\xrightarrow{j_s}H^1(C_{s,U})
 \xrightarrow{t_s}P_s\to0,\qquad j_s[z]=\delta_s[z].
```

The direct sum of local comparisons $L=T_A\oplus T_B$ induces $p:P_c\to P_f$, so $q,T_U,p$ form a morphism between two short exact sequences. The snake sequence of this morphism is

```math
0\to\ker q\to\ker T_U\to\ker p
 \xrightarrow{\partial_{\mathrm{sn}}}\mathop{\mathrm{coker}}\nolimits q
 \to\mathop{\mathrm{coker}}\nolimits T_U\to\mathop{\mathrm{coker}}\nolimits p\to0.
```

Its connecting morphism is given by the explicit formula: lift $a\in\ker p$ to $b\in H^1(C_{c,U})$; then there is a unique $z\in Q_f$ with $T_Ub=j_f(z)$, and we set $\partial_{\mathrm{sn}}(a)=[z]$. Two lifts differ by an element of $j_c(Q_c)$, so the difference in $z$ lies in $q(Q_c)$. Exactness at each spot can be checked directly from this formula: for instance, if $[z]$ lies in the kernel of the next map, then $j_f(z)=T_Ub$ for some $b$, and $[z]$ is the connecting image of $t_cb\in\ker p$; likewise, if $[b_f]$ vanishes in $\mathop{\mathrm{coker}}\nolimits p$, choose $a_c$ with $t_fb_f=p(a_c)$ and a lift $b_c$ of $a_c$, so $b_f-T_Ub_c\in j_f(Q_f)$ lifts back to the previous image. The remaining spots follow from the same kernel-image identifications in the short exact sequences.

Since $L$ is an isomorphism, $p$ is injective. Moreover,

```math
P_f\longrightarrow Z,\qquad y\longmapsto r_c^1(L^{-1}y)
```

is surjective with kernel $p(P_c)$. The image lies in $Z$ because $H^1(u_I)r_c^1=r_f^1L$; conversely, if $z=r_c^1(x)\in\ker H^1(u_I)$, then $Lx\in P_f$ maps to $z$. Hence $\mathop{\mathrm{coker}}\nolimits p\cong Z$, and Equation (16.25a) follows from the snake sequence.

The inclusion into the cokernel is $[z]\mapsto[\delta_fz]$ and the projection is $[b_f]\mapsto r_c^1(L^{-1}t_fb_f)$. Thus this sequence has the actual cokernel of the original global comparison as its middle term. For each Law-valued component, replacing $A,B$ by their intersections with that value set and taking actual cell intersections gives the same construction, and taking the finite direct sum yields the sequence for the entire Law family. □

## 16.10 Source-Indexed Complexes Generating All Ordered Tuples

**Lemma 16.26 (Vanishing of all-tuple generation preserving Sources).**
Assign to each Source $s$ a finite set of vertices $V_s$ supported by that Source. Keep coordinates labeled by Source names, and generate as edges all ordered pairs and as faces all ordered triples belonging to the same $s$, allowing repeated vertices. For any commutative ring $\Lambda$, the complex obtained by this generation rule,

```math
B^0=\bigoplus_s\Lambda^{V_s},\qquad
B^1=\bigoplus_s\Lambda^{V_s\times V_s},\qquad
B^2=\bigoplus_s\Lambda^{V_s^3},
```

has vanishing $H^1$, where the differentials are

```math
(da)_s(u,v)=a_s(v)-a_s(u),\qquad
(dz)_s(u,v,w)=z_s(u,v)-z_s(u,w)+z_s(v,w).
```

**Proof.** For each $V_s\ne\varnothing$, choose a root $r_s\in V_s$, and for a cocycle $z$ set $a_s(v)=z_s(r_s,v)$. The cocycle condition on the generated face $(r_s,u,v)$ reads $z_s(r_s,u)-z_s(r_s,v)+z_s(u,v)=0$, so $da=z$. Empty $V_s$ contribute zero components. □

This hypothesis is the rule that keeps each Source in a separate coordinate and generates all pairs and all triples on its support. Because Definition 16.1 merges witnesses of multiple Sources with the same Law value into a single cell coordinate, one must also verify this per-Source coordinate condition when applying the lemma. The vanishing of generated degree-$1$ cohomology is explained by this explicit primitive from the chosen root.

## 16.11 Geometry Realizing Diagnostic Dimensions

Coincidences of values as the realization varies produce a wide range of changes in diagnostic dimension. We construct these changes from the same primitive presentations.

**Theorem 16.27 (Realization of constructible diagnostic dimensions).**
Take a finitely presented affine scheme $B$ over a commutative ring $k$, and let $\beta:|B|\to\mathbb N$ be a finite-valued function that is constant on a partition defined by zero/nonzero conditions of finitely many regular functions.
One can construct $B$ as a realization scheme from finitely many primitive operations, Laws, and named generators, and construct from regular readouts and a finitely supported cell system on $B$ a complex as in Construction 16.8 such that, for any diagnostic coefficient field $\Lambda$,

```math
\dim_\Lambda H^1((\mathscr D_B)_{\bar b})=\beta(b).
```

On the other hand, for $B=\mathrm{Spec}\,\mathbb Q[\lambda,\mu]$ and $\beta=\mathbf1_{V(\lambda)\cap D(\mu)}$, there exists no pseudo-coherent $\mathcal O_B$-complex having the same first Betti number of derived fibers at every point.

**Proof.**
In [Lemma D.2 and Theorem D.3](../appendix-d-finite-roots-and-stalks/), the indicator function of a single locally closed subset was constructed from cycle-edge readouts and full-support Sources, and $\beta$ was obtained by taking a finite direct sum. The same proof uses coefficients of rank-$1$ primitive unary operations as coordinates and constructs $B$ itself from polynomial Laws.
For the second half, specialization from the generic point of $V(\lambda)$ to the origin drops the dimension from $1$ to $0$. The rank calculation for three-term free complexes in [Lemma D.4 and Proposition D.5](../appendix-d-finite-roots-and-stalks/) shows that the first Betti number of derived fibers of a pseudo-coherent complex is upper semicontinuous, a contradiction. □

This theorem connects the geometry of the realization scheme and the geometry of diagnostic étale sheaves using the same primitive input. The residue fields of the former and the diagnostic coefficient field $\Lambda$ are specified separately, and their dimensions are compared as integers.

## 16.12 Integer Obstructions, Finite Prime Powers, and Designated Comparisons

The harmonic projection of an integer cocycle decides membership in the coboundary image over the real numbers. To recover an actual integer repair, one must preserve the torsion of the same complex. In [Sections C.5–C.7 of Appendix C](../appendix-c-homological-constructions/), for a finite free complex with specified integer bases, a finite test set and repair are constructed from integer polynomials. Here we connect this criterion to primitive operations and the original comparison map.

**Construction 16.28 (Integer repair matrices from primitive operations).**
Take the finite cell presentation of Chapter 11, a fixed closed subpresentation $P$, candidate names and admissible scope $S$, and assume that the kernel at each vertex is a finite free abelian group $A_v$ with an integer basis. The kernel transport $\rho_e$ generated from Equation (11.1) is an invertible integer matrix. Path sums $T_w$ and differentials $d^0,d^1,d^2$ are built from addition and integer matrix multiplication as in Equation (11.3). Removing coordinates of fixed cells and setting correction coordinates on forbidden edges to zero yields $C_S^1,C_S^2,C_S^3$. The term $C_S^0$ is the integer kernel of $d^0b=0$ on forbidden edges, for which a basis can be obtained by elementary integer row and column operations. In these bases, $C_S^\bullet$ is a finite free integer complex.

The mismatch $\delta$ obtained from actual faces satisfies $d^2\delta=0$. Setting $z=-\delta$, repair is the equation $d^1h=z$, and from a solution one reconstructs the original operations via $L_e^h=\iota(h_e)\widetilde L_e$. Consequently, Theorem C.5 applied to $g_2=\det'((d^1)^\top d^1)$ from Lemma C.4 gives a finite arithmetic criterion equivalent to the existence of the designated actual repair. Reconstructing an integer solution from congruence solutions uses the same $d^1$ and the same operational action. Applying the same construction in degree $1$ to the difference of two repairs decides the existence of an integer re-identification connecting them.

The integer diagnostic complex of Definition 16.1 is also a finite free integer complex with basis given by the labeled visible cells. Because the comparison of Proposition 16.2 is an integer matrix consisting of evaluation on mapped cells and zero on degenerate cells, the same criterion applies. The coefficients of Construction 16.12 form a free abelian group with basis given by the connected components of the relation, and the map sending each generator to the basis element of its label is defined over $\mathbb Z$. Extending this integer comparison to $\mathbb Q$ yields the comparison of Section 16.5.

**Theorem 16.29 (Finite condition for zero-reflection preserving the original comparison).**
Take a designated comparison $F:C^\bullet\to D^\bullet$ of finite free integer complexes. Let $(z_j,b_j)$ be an integer basis for the kernel of the integer matrix

```math
M_F^n=
\begin{pmatrix}d_C^n&0\\F^n&-d_D^{n-1}\end{pmatrix}
:C^n\oplus D^{n-1}\longrightarrow C^{n+1}\oplus D^n.
```

Then the following three conditions are equivalent:

1. For every integer cocycle $z$, if $[Fz]=0$ then $[z]=0$.
2. For every $j$, $z_j\in\mathop{\mathrm{im}}d_C^{n-1}$.
3. For every $j$, the real harmonic projection satisfies $h_C(z_j)=0$, and for every one of the finitely many prime powers $p^\alpha\parallel g_n(C)$, we have $[z_j\bmod p^\alpha]=0$.

**Proof.**
Elements of the kernel are precisely pairs satisfying $d_Cz=0$ and $Fz=d_Db$. Therefore, the image of the map sending $(z,b)$ to the cohomology class $[z]$ is $\ker H^n(F)$. Because this map is a group homomorphism, the images $[z_j]$ of an integer basis of the kernel generate its image, establishing the equivalence of 1 and 2. The equivalence of 2 and 3 is Theorem C.5 for the same integer complex $C$.

In the cone sign convention of Section 16.2, the same pairs correspond to cocycles $(b,-z)\in\mathrm{Cone}(F)^{n-1}$. Thus the condition above finitely tests from the matrix of the primitive comparison $F$ whether the image of the projection $H^{n-1}(\mathrm{Cone}(F))\to H^n(C)$ in the long exact sequence vanishes. No operation of replacing the comparison map by another convenient map is involved. □

To generate the map $F$ of this theorem from a comparison of primitive operations, one uses over the same typed cells integer maps $\phi_v:A_v\to A'_v$ between kernels that preserve transport, namely $\phi_t\rho_e=\rho'_e\phi_s$. Applying $\phi$ at the target of each cell gives $\phi T_w=T'_w\phi$ by induction on path length, and taking differences on faces and $3$-cells yields $Fd=d'F$. Since fixed cells and zeros on forbidden edges are also preserved, a map $F_S:C_S\to C'_S$ is generated. When the primitive comparison transports reference operations and designated face comparisons, Equation (11.2) gives $F_S\delta=\delta'$, and Equation (11.1) also transports correction actions and all re-identifications. Theorem 16.29 for $n=2$ decides zero-reflection of designated defects through this same $F_S$.

When dealing with a single designated defect, it suffices to apply the arithmetic criterion of Construction 16.28 to that defect. Theorem 16.29 is a condition testing zero-reflection across all integer cocycles, and this universal quantification cannot be concluded from a single successful instance.

**Example 16.30 (Torsion left by a face and nontrivial transport).**
Take the tower of categories projecting the integer affine group $\mathbb Z\rtimes\{1,-1\}$ onto its linear part $\{1,-1\}$ and then onto a point. Because all morphisms in the groups are invertible, the strong opcartesian property of Setting 11.1 holds, and the kernel of the projection is the translation group $\mathbb Z$.

Take a single vertex, and fix that vertex together with the loops $a(x)=-x$ and $r(x)=x+1$. Take the reference for a modifiable loop to be $e(x)=x$, and specify the face Law, in standard function composition notation, as

```math
a\circ e\circ a=r\circ e.
```

Take the designated face comparison to be the identity, with no $3$-cells. Transport along $a$ is $-1$ and transport along $r,e$ is $1$, so the transports along both paths agree. Substituting the correction $e_h(x)=x+h$ yields $x-h$ on the left-hand side and $x+h+1$ on the right-hand side. Hence

```math
C_S^0=0,\quad C_S^1=\mathbb Z,\quad C_S^2=\mathbb Z,
\qquad d^1=-2,\quad\delta=-1,
\qquad -2h=1.
```

A real repair $h=-1/2$ exists and the real harmonic projection vanishes. Yet no integer repair exists, and the class $[-\delta]=[1]$ designated in $H^2(C_S)=\mathbb Z/2\mathbb Z$ is nonzero. The test specified by $g_2=4$ is $-2h=1$ over $\mathbb Z/4\mathbb Z$, which has no solution.

Now transport the operations along the homomorphism $(v,\varepsilon)\mapsto(2v,\varepsilon)$ of the integer affine group. This preserves $a$ and sends the fixed operation $r$ to $r'(x)=x+2$. The generated comparison is $F^1=F^2=2$ and the target defect is $\delta'=-2$. The target repair $-2h'=2$ has an integer solution $h'=-1$. The original comparison induces the zero map on $\mathbb Z/2\mathbb Z$ and does not reflect zero. In Theorem 16.29, $(z,b)=(1,-1)$ satisfies $F^2z=d^1b$, and its integer class is detected by the prime-power test. Thus, while retaining the face, nontrivial transport, fixed operations, and the original comparison in full, one distinguishes vanishing over $\mathbb R$ from the existence of an integer repair.

For lower bounds on integer periods, one applies Proposition C.9 to the same generated complex. For example, on a triangle with no face the integer period is $z_1+z_2+z_3$, so any nonzero harmonic norm is at least $1/\sqrt3$. Because the real harmonic projection of a torsion class vanishes, this lower bound and the finite prime-power condition provide distinct information.

## 16.13 Eigenvalue Root Diagnostics and Selection on Quotients

**Construction 16.31 (Spectral root diagnostics from primitive operations).**
Over the family of finite locally free realizations of Chapter 6, use the primitive unary linear operations and substitutions of designated sections into multilinear operations from Construction D.7. From type-compatible compositions, sums, and scalar multiples, form finitely many endomorphisms $A_{\ell,s}:E_{r(\ell,s)}\to E_{r(\ell,s)}$. Under a change of frame, these transport by conjugation via the right action of Equation (6.4).
For the same supports $S_\sigma$ as in Construction 16.8, set

```math
P_{\sigma,\ell}(z)=\prod_{s\in S_\sigma}\det(z1-A_{\ell,s}),
\qquad
Z_{\sigma,\ell}=\mathrm{Spec}_B\mathcal O_B[z]/(P_{\sigma,\ell}).
```

For a face $\tau\subset\sigma$, we have $P_{\sigma,\ell}\mid P_{\tau,\ell}$, so closed immersions of root schemes yield restriction maps on functions. Summing these with the same incidence numbers as the differential in Construction 16.8 defines $\mathscr D_{\mathrm{sp}}$.

**Theorem 16.32 (Stalks, base change, and descent to the quotient stack).**
At each geometric point, the complex of Construction 16.31 recovers the complex of functions on the sets of distinct eigenvalues of the primitive endomorphisms within each support. For any change of coefficient scheme $g:B'\to B$, there is a natural isomorphism

```math
g^{-1}\mathscr D_{\mathrm{sp},B}\cong\mathscr D_{\mathrm{sp},B'}
```

preserving face restrictions and differentials. This complex descends to the realization quotient stack $[X_{\boldsymbol n}/G_{\boldsymbol n}]$ of Chapter 6.
Moreover, for each root scheme $Z=Z_{\sigma,\ell}$, suppose that over a connected base $U\to B$ with a geometric base point we are given a finite étale $U$-scheme $R$ and a closed immersion $R\hookrightarrow Z_U$ with nilpotent defining ideal (if $Z_U$ itself is finite étale, take $R=Z_U$). Then global selection of a single root as a section $U\to R$ of $R$ is equivalent to the monodromy action on the set of roots at the geometric base point having a fixed point.

**Proof.**
Apply [Lemma D.6](../appendix-d-finite-roots-and-stalks/)—which computes stalks without enumerating roots of polynomials in advance—to each cell. Inclusions from divisibility between faces agree with inclusions of root sets, so the isomorphism commutes with differentials.
Conjugation of primitive endomorphisms does not change characteristic polynomials. Hence the isomorphisms identifying the root coordinate $z$ over the frame torsor satisfy the cocycle condition, and the test-scheme-wise construction of [Theorem D.8](../appendix-d-finite-roots-and-stalks/) yields the complex of sheaves on the quotient.
Under the final hypothesis, the root sets of $R$ and $Z_U$ at geometric points coincide. Applying [Proposition D.9](../appendix-d-finite-roots-and-stalks/) to the finite étale scheme $R$ and gluing selections on the numbering torsor over overlaps puts sections of $R$ in correspondence with fixed points of monodromy. Composing such a section with the closed immersion gives an actual root $U\to Z_U$. Note that in addition to constancy of the number of roots, we specify $R$ and its closed immersion here. □

Over a field of characteristic other than $2$, both $z(z-t)$ and $z^2-t$ have two roots for $t\ne0$; however, the former has two global roots whereas in the latter the two roots are exchanged, so no single root can be selected globally. Example D.10 computes this discrepancy together with the decomposition into invariant and antisymmetric parts that holds precisely when $2$ is invertible in the diagnostic coefficients. The difference between observations reading only the number of roots and observations selecting a single eigenvalue connects to the fiberwise selection conditions of [Chapter 20](../ch20-observation-sufficiency/).

When scalar values of primitive expressions are invariant under base change, Construction 16.8 descends to the quotient by the same procedure. When reading non-invariant entries such as $A_{11}$, one retains a frame or an equivalent specification of vectors and covectors. For presentations that simultaneously vary the codomain, one specifies the codomain isomorphisms and their composition conditions before comparing restrictions. These conditions and concrete examples are given in Section D.5 of Appendix D.

[Next Chapter: Occurrence Identity and Observation Vocabulary](../ch17-occurrence-identity/)
