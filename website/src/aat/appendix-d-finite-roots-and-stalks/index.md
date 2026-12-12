---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Appendix D: Finite Root Schemes, Diagnostic Dimension, and Descent"
heading: "Appendix D: Finite Root Schemes, Diagnostic Dimension, and Descent"
eyebrow: "Appendix D"
abstract: "Proves that the pushforward of a constant sheaf on a finite root scheme reads the set of distinct values at every geometric point, realizes arbitrary constructible diagnostic dimension functions primitively, separates them from derived fibers of pseudo-coherent complexes, and extends the construction to spectral roots, quotient-stack descent, and root selection."
description: "Appendix D of the SHIGURE monograph on Algebraic Architecture Theory: sections and stalks of finite root schemes, chart comparison, primitive realization of diagnostic dimensions, contrast with derived fibers, monic polynomials and spectral diagnostics, and monodromy of root selection."
order: 130
llmsLabel: "AAT Appendix D: Finite Root Schemes, Diagnostic Dimension, and Descent"
sourcePath: "docs/aat/algebraic_geometric_theory/appendix_d_finite_roots_and_stalks.md"
---

The diagnostic families constructed in Chapter 16 are defined as sheaves that keep the coefficient ring of realizations separate from the diagnostic coefficient ring.
In this appendix, we prove that the pushforward of a constant sheaf on a finite root scheme built from finitely many regular readouts reads the set of distinct values at each geometric point.
We also prove the primitive realization of constructible diagnostic dimensions, give an example where that dimension cannot be recovered by derived fibers, construct root diagnostics from general characteristic polynomials, and establish descent to the realization quotient as well as global root selection.

## D.1 Sections of Finite Root Schemes

First, we review the definitions of the constant sheaf on the small étale site and its stalks as used in this appendix.
The small étale site of a scheme $B$ is the site whose objects are étale schemes over $B$, whose morphisms are $B$-morphisms between them, and whose coverings are families of étale morphisms that are jointly surjective.
For a set or ring $\Lambda$, the constant sheaf $\underline\Lambda$ is the sheaf obtained by sheafifying the constant presheaf.
Its sections are étale-locally constant, and hence take a single value on each connected component.
For a geometric point $\bar b:\mathrm{Spec}\,\Omega\to B$ with $\Omega$ an algebraically closed field, the stalk at $\bar b$ is defined as the colimit of sections over étale neighborhoods of $\bar b$.

The following lemma provides the foundation for recovering the Law-valued complex of Definition 16.1 at each geometric point from the family of diagnostic complexes in Chapter 16.

**Lemma D.1 (Stalks and Base Change for Finite Root Schemes).**
Let $B=\mathrm{Spec}\,A$ be an affine scheme and let $f_1,\ldots,f_m\in A$ be finitely many elements. Set

```math
Z=\mathrm{Spec}\,A[z]/\prod_{i=1}^m(z-f_i),\qquad p:Z\to B
```

where for $m=0$ we set $Z=\varnothing$ to be the empty scheme.
Then, for any diagnostic coefficient ring $\Lambda$ and any geometric point $\bar b:\mathrm{Spec}\,\Omega\to B$, there is a natural isomorphism

```math
(p_*\underline\Lambda)_{\bar b}
 \cong\Lambda^{\{f_1(\bar b),\ldots,f_m(\bar b)\}}.
```

Furthermore, for any morphism $g:B'\to B$ and the finite morphism $p':Z'\to B'$ obtained by pullback, we have $g^{-1}p_*\underline\Lambda\cong p'_*\underline\Lambda$.
Moreover, for the closed immersion of finite root schemes corresponding to a subset of the family of elements, this isomorphism commutes with restriction of functions along the inclusion of value sets.

**Proof.**
The proof proceeds in three stages: decomposing the finite algebra over the strictly local ring, identifying sections and stalks, and verifying base change.

First, let $A^{\mathrm{sh}}$ be the colimit of the coordinate rings of all affine étale neighborhoods of the geometric point $\bar b$.
This is the strictly local ring at the given geometric point: it is a local ring whose residue field is separably closed.
These two properties follow from the fact that on any affine neighborhood one can restrict to the basic open neighborhood $D(s)$ of an element $s$ not vanishing at the chosen point, and that any finite separable extension of the residue field can be incorporated into an étale neighborhood.
Below, using the fact that all roots of the polynomial are given by the specified functions $f_i$, we decompose the corresponding finite algebra directly.

Group the elements $f_i$ according to their values in the residue field, and form one block by multiplying together the factors corresponding to roots with the same residue value.
For two roots $f_i,f_j$ having distinct residue values, the difference $f_i-f_j$ is a unit in $A^{\mathrm{sh}}$, so polynomial factors belonging to different blocks are coprime.
Therefore, by the Chinese Remainder Theorem, $A^{\mathrm{sh}}[z]/\prod_{i=1}^m(z-f_i)$ decomposes as the direct product over the blocks.
The residue algebra of each block has the form $\kappa[z]/(z-a)^r$, which has a unique prime ideal.
Since every maximal ideal of a finite algebra lies over the maximal ideal of the base local ring, each block is a local ring.
Hence the spectrum of each block is connected, and there is one connected component for each distinct root value.

Next, we use this decomposition to compute the stalk.
A section of the constant sheaf $\underline\Lambda$ on this finite disjoint union amounts to assigning one value in $\Lambda$ to each connected component.
Let us verify that this indeed coincides with the colimit defining the stalk.
The partition into finitely many connected components is represented by finitely many idempotents in the finite algebra.
The coefficients of these idempotents, together with the finitely many equations expressing idempotency, orthogonality, and that their sum is $1$, are all defined over some single étale neighborhood.
Therefore, a section assigning finitely many values to the components descends to that étale neighborhood.
Conversely, the finite root scheme over each affine neighborhood is quasi-compact, so a locally constant section takes only finitely many values. By Lemma B.1, the preimage of each value is represented by an idempotent. If two sections agree over $A^{\mathrm{sh}}$, then the idempotents for each value are equal in the colimit as well. Since étale neighborhoods admit common refinements and the colimit of coordinate rings is filtered, these finitely many equalities already hold over some common étale neighborhood. This gives injectivity of the stalk map.
We thus obtain the two-way identification between the stalk colimit and the function module on the right-hand side.
Note that for the empty family of roots ($m=0$), the sections form the zero module, and the right-hand side is also the zero module as the module of functions on the empty set, so the same formula applies.

Finally, we show base change and compatibility with closed immersions.
Pulling back locally constant functions along $g$ defines the canonical comparison morphism $g^{-1}p_*\underline\Lambda\to p'_*\underline\Lambda$.
Take an arbitrary geometric point of $B'$, restrict to an affine open neighborhood containing it, and apply the calculation from the first half.
The roots appearing on both sides are both the images of the same $f_i$ under pullback, so under the above decomposition this comparison morphism acts as the identity on each root component.
A morphism of sheaves that is an isomorphism on the stalks at all geometric points is an isomorphism of sheaves (injectivity follows because two sections agreeing on all stalks agree locally; surjectivity follows by extending a preimage at each geometric point to a neighborhood and gluing by uniqueness).
Moreover, the closed immersion corresponding to an inclusion of supports from a subfamily sends each root to the point with the same value, so the induced map on sections coincides with restriction of functions along the inclusion of value sets. □

Note that what this proof reads is the set of distinct values with root multiplicities removed.
For example, in $A=k[\epsilon]/(\epsilon^2)$, the two readouts $0$ and $\epsilon$ are distinct as elements of the ring, but take the same value $0$ at every geometric point.
Consequently, the corresponding stalk is $\Lambda$.
On the other hand, the $A$-valued state and operation information carried by the realization itself continues to be preserved in the semantic categories and realization families of Chapters 4–8.

## D.2 Comparison of Charts

Finally, we verify the conditions for gluing root sheaves constructed on local affine charts globally.
On the overlap of two affine charts carrying the same readouts, the coefficients of the pulled-back root polynomials coincide.
Because the base-change isomorphism of Lemma D.1 acts as the identity on each root component, it automatically satisfies the cocycle condition on triple overlaps.
Therefore, the root sheaves defined on each chart and the diagnostic complexes constructed from support restrictions glue consistently across all charts.

When readouts depend on the choice of frame, one must also compare the expressions for the readouts after a frame change.
Furthermore, to descend to a quotient by a group action, one must separately verify invariance of the readouts under that action, or commutativity with a specified isomorphism of the target space.
The mere fact that sheaves can be constructed on each chart does not automatically imply the descent condition to the quotient.

## D.3 Primitive Realization of Diagnostic Dimension

The sheaf of a finite root scheme changes its number of coordinates according to coincidences among readout values. Using this property, we can realize every dimension function built from finitely many zero and non-zero conditions.

**Lemma D.2 (Indicator Function of a Locally Closed Set).**
Let $k$ be a commutative ring, $A=k[x_1,\ldots,x_m]/(F_1,\ldots,F_q)$ a finitely presented $k$-algebra, $B=\mathrm{Spec}\,A$, and $g_1,\ldots,g_r,h\in A$.
From primitive readouts and supports as in Chapter 16, one can construct a diagnostic complex such that for any diagnostic coefficient ring $\Lambda$, its first cohomology at a geometric point $\bar b$ is

```math
H^1(\mathscr D_{\bar b})\cong
\begin{cases}
\Lambda,&g_1(b)=\cdots=g_r(b)=0,\ h(b)\ne0,\\
0,&\text{otherwise,}
\end{cases}
```

where the equalities and non-vanishing are conditions in the residue field.

**Proof.**
Arrange $n=\max(3,r+1)$ vertices $v_0<\cdots<v_{n-1}$ in cyclic order, and let $e_0,\ldots,e_{n-1}$ be the edges of the resulting cycle. Take the ambient cell complex to be the $2$-skeleton of the simplex, with one edge $(v_i,v_j)$ ($i<j$) and one triangle $(v_i,v_j,v_k)$ ($i<j<k$) for each strictly increasing tuple. Do not add tuples with repeated vertices or alternative orderings as independent cells, and define faces and signs from this vertex ordering.
Let each Source $s_i$ belong only to the two endpoints of $e_i$, with readouts $0,g_1,\ldots,g_r$ in order, and $0$ on any remaining edges. Add one further Source $s_*$ belonging to all vertices, with readout $h$. Generate the supports of higher-dimensional cells by intersecting the vertex supports.

Evaluate the values at a geometric point. The visible cell complex for the value $h(b)$ is the entire $2$-skeleton. The first cohomology of this complex is $0$: indeed, given an edge cocycle $c$, setting $a(v_0)=0$ and $a(v_i)=c(v_0,v_i)$ ($i>0$) yields $c(v_i,v_j)=a(v_j)-a(v_i)$ by the cocycle condition on triangles. When traversing the cycle, each edge is oriented according to the vertex order, and its sign is reversed when traversed in the opposite direction.

For any other value $a\ne h(b)$, the visible cell complex consists solely of the cycle edges whose readout value is $a$ together with their endpoints. Any proper subgraph of the cycle is a forest, so setting the value at the root of each component to $0$ and summing $c$ along edges gives $da=c$. When the visible complex is the entire cycle, summing around the cycle yields a surjection $C^1\to\Lambda$ whose kernel coincides with $\mathrm{im}\,d^0$ by the same integration. Hence the first cohomology is $\Lambda$.

Because one edge has value $0$, the entire cycle takes the same value if and only if $g_i(b)=0$ for all $i$. That value differs from the value of the globally supported Source if and only if $h(b)\ne0$. Taking the direct sum over the blocks for each value yields the stated formula. For the empty list of conditions ($r=0$), one assigns $0$ to all three edges; the same construction also applies when the set or scheme is empty. □

**Theorem D.3 (Realization of Finite-Valued Diagnostic Dimensions).**
Let $\beta:|B|\to\mathbb N$ be a finite-valued function that is constant on each stratum of the partition determined by the zero and non-zero conditions for finitely many elements $a_1,\ldots,a_N\in A$.
Then one can construct a finite primitive presentation, its realization scheme $B$ with named generators, readouts given by primitive expressions, and a finite support cell complex such that for every diagnostic coefficient field $\Lambda$,

```math
\dim_\Lambda H^1(\mathscr D_{\bar b,\Lambda})=\beta(b)
```

holds at all geometric points.

**Proof.**
For each subset of vanishing indices $Z\subseteq\{1,\ldots,N\}$, write the corresponding piece of the partition as

```math
B_Z=V(a_i:i\in Z)\cap
D\!\left(\prod_{i\notin Z}a_i\right),
```

with the empty product understood as $1$. Let $\beta_Z$ be the value of $\beta$ on $B_Z$, and take $\beta_Z$ copies of the input from Lemma D.2. Give distinct names to the cells and Sources of each copy, and place the supports within that copy. Since the complex in each degree is a finite direct sum, its first cohomology is also a finite direct sum, and its dimension is $\sum_Z\beta_Z\mathbf1_{B_Z}=\beta$. The zero function is represented by the empty direct sum.

We also construct the realization scheme itself from primitive data. Take a rank-$1$ sort $E$ with a designated basis generator $e$, together with unary linear operations $u_1,\ldots,u_m:E\to E$. Over any $k$-algebra $R$, one can write $u_i(e)=x_i e$ uniquely. Imposing the primitive Laws $F_j(u_1,\ldots,u_m)=0$ formed from composition, addition, and scalar multiplication of operations, the realizations are precisely the tuples satisfying $F_j(x_1,\ldots,x_m)=0$. Hence the realization scheme with generators of Chapter 6 is $\mathrm{Spec}\,A$.
Evaluating polynomial representatives of each $a_i,g_i,h$ as the same operator expressions yields the required regular readouts. Differences between representatives belong to $(F_1,\ldots,F_q)$, so the evaluation agrees on all realizations. Thus both the coefficient space and the diagnostic complex are generated from the same primitive presentation. □

## D.4 Difference from Dimensions of Derived Fibers

Here we use the condition that a complex of $\mathcal O_B$-modules is **pseudo-coherent** to mean that locally it can be represented by a bounded-above complex of finite-rank free modules. This is the same derived-category condition normally used on schemes of finite type.

**Lemma D.4 (Upper Semicontinuity of the First Betti Number).**
For a pseudo-coherent complex $E$, the function

```math
b\longmapsto
\dim_{\kappa(b)}H^1(E\otimes_{\mathcal O_B}^{\mathbf L}\kappa(b))
```

is upper semicontinuous.

**Proof.**
On a neighborhood of any point, take a bounded-above complex $P^\bullet$ of finite-rank free modules representing $E$, and compute the derived tensor product as $P^\bullet\otimes\kappa(b)$. Only the three terms $P^0\xrightarrow{A}P^1\xrightarrow{B}P^2$ with $BA=0$ enter into the first cohomology. On a neighborhood where the ranks of the free modules are constant, setting $n_1=\mathrm{rank}\,P^1$ gives

```math
\dim H^1(P^\bullet\otimes\kappa(b))
=n_1-\mathrm{rank}\,A(b)-\mathrm{rank}\,B(b).
```

The sum of the two ranks is the rank of the block-diagonal matrix $\mathrm{diag}(A,B)$. The condition that this rank be at most $n_1-r$ is the closed condition that all minors of size $n_1-r+1$ vanish. Therefore the set where the Betti number is at least $r$ is closed on each neighborhood, and hence globally closed. Even if the complex extends infinitely into negative degrees, this three-term calculation is unchanged. □

**Proposition D.5 (Impossibility of Pseudo-Coherent Realization on All Fibers).**
Over $B=\mathrm{Spec}\,\mathbb Q[\lambda,\mu]$, take the diagnostic of Lemma D.2 with the three edge Source values $0,\lambda,0$ and the globally supported Source value $\mu$. For any diagnostic coefficient field, the first cohomology dimension is

```math
\beta(b)=\mathbf1_{V(\lambda)\cap D(\mu)}(b).
```

There exists no pseudo-coherent $\mathcal O_B$-complex that gives this function as the first Betti number of its derived fibers at all points. In particular, no perfect complex does so either.

**Proof.**
The dimension formula follows from Lemma D.2. At the generic point of the line $V(\lambda)$, we have $\mu\ne0$, so the dimension is $1$; at its specialization, the origin, the dimension is $0$. Therefore the set $\{b\mid\beta(b)\ge1\}=V(\lambda)\cap D(\mu)$ is not closed. This contradicts Lemma D.4. Since a perfect complex is locally representable by a bounded complex of finite-rank free modules, the same contradiction applies. □

In this example, the geometric coefficient field is $\mathbb Q$, while the diagnostic coefficient field $\Lambda$ can be chosen independently. What is being compared are the integer values of the two dimensions. The complex of étale sheaves in Theorem 16.9 actually achieves the values above, and its construction does not use derived tensor products of $\mathcal O_B$-modules.

## D.5 General Monic Polynomials and Spectral Roots

Eigenvalues cannot in general be enumerated as single-valued regular functions on the base. We therefore extend Lemma D.1 to polynomials without a specified factorization.

**Lemma D.6 (General Finite Root Schemes).**
For any scheme $B$ and any monic polynomial $P(z)\in\Gamma(B,\mathcal O_B)[z]$, set $Z=\mathrm{Spec}_B(\mathcal O_B[z]/(P))$ and $p:Z\to B$. The degree-zero polynomial $P=1$ is also allowed.
For any ring $\Lambda$ and any geometric point $\bar b:\mathrm{Spec}\,\Omega\to B$, there is a natural isomorphism

```math
(p_*\underline\Lambda)_{\bar b}
\cong\Lambda^{\{a\in\Omega\mid P_{\bar b}(a)=0\}}.
```

This isomorphism commutes with arbitrary base change and with restriction along closed immersions induced by divisibility of monic polynomials.

**Proof.**
Pass to the strictly local ring $A^{\mathrm{sh}}$ at the geometric point. The residue algebra of the finite free algebra $E=A^{\mathrm{sh}}[z]/(P)$ is an Artin algebra, so it splits as a finite direct product of local Artin algebras. Since the residue field is separably closed, the residue field of each factor is a finite purely inseparable extension of it. Hence each factor has a unique point over the algebraically closed field $\Omega$, and the factors are indexed by the distinct roots of $P_{\bar b}$.

The idempotents giving this decomposition lift uniquely to $E$. To see existence explicitly, write an unknown element $e$ in a finite free basis and consider the equation $e^2-e=0$. Its linearization is $v\mapsto(2e-1)v$, which is invertible at a residue idempotent since $(2e-1)^2=1$. Because there are finitely many coefficients in the equation, it descends to a single étale neighborhood, and the solution scheme restricted to the locus where the Jacobian is invertible becomes a new étale neighborhood passing through the specified residue solution. Since this is an object in the neighborhood system forming the strictly local ring, a solution exists in the colimit. Uniqueness follows because for two commuting idempotents $e,f$, their difference satisfies $(e-f)(e+f-1)=0$, and when they have the same residue value, $e+f-1$ is a unit. Applying uniqueness to the products and sums of the lifted idempotents preserves orthogonality and the relation that their sum is $1$.

Hence $E$ is a direct product of local finite algebras indexed by the same root set. Since every maximal ideal of each factor lies over the maximal ideal of the base, and its residue algebra is local, each factor is itself local, and its spectrum is connected. A section of the constant sheaf is a single value on each connected component. As in Lemma D.1, the finitely many idempotents and their relations descend to a single étale neighborhood, so this computes the stalk of the pushforward.

The comparison morphism for any base change assigns the same value to the same root in the geometric fiber. It is therefore an isomorphism on the stalks at all geometric points, hence an isomorphism of sheaves. Since $Z_Q\hookrightarrow Z_P$ induced by $Q\mid P$ is the inclusion of root sets at geometric points, restriction coincides with restriction of functions along that inclusion. □

**Construction D.7 (Spectral Diagnostics of Primitive Endomorphisms).**
Let $B$ be a scheme parameterizing finite locally free realizations as in Chapter 6. Use primitive unary linear operations, together with unary linear maps obtained from multilinear operations by fixing all arguments except one to sections generated from $0$-ary operations. For each $\ell,s$, generate an endomorphism $A_{\ell,s}:E_{r(\ell,s)}\to E_{r(\ell,s)}$ from type-compatible compositions, sums, and scalar multiples of these. Fix the ranks and preserve this expression itself under changes of coefficient scheme and frame changes.
For finite supports $S_\sigma$ that grow upon passing to faces, set

```math
P_{\sigma,\ell}(z)=
\prod_{s\in S_\sigma}\det(z\,1-A_{\ell,s}),\qquad
Z_{\sigma,\ell}=\mathrm{Spec}_B\mathcal O_B[z]/(P_{\sigma,\ell}).
```

Because the determinant is invariant under frame changes, this polynomial is defined independently of any choice of basis. Rank-zero terms and products over empty support are taken to be $1$.
For a face $\tau\subset\sigma$, we have $S_\sigma\subseteq S_\tau$, so $P_{\sigma,\ell}\mid P_{\tau,\ell}$, giving a closed immersion $i_{\sigma\tau}:Z_{\sigma,\ell}\hookrightarrow Z_{\tau,\ell}$. Writing $r_{\sigma\tau}$ for the induced restriction of functions, define

```math
\mathscr D_{\mathrm{sp}}^n=
\bigoplus_{\dim\sigma=n,\ell}(p_{\sigma,\ell})_*\underline\Lambda,
\qquad
(dc)_\sigma=\sum_{\tau\prec\sigma}[\sigma:\tau]\,
r_{\sigma\tau}(c_\tau).
```

Because two-step restrictions satisfy $r_{\sigma\tau}r_{\tau\upsilon}=r_{\sigma\upsilon}$, cancellation of cell incidence numbers yields $d^2=0$.

**Theorem D.8 (Stalks, Base Change, and Descent of Spectral Diagnostics).**
The stalk at a geometric point of the complex in Construction D.7 is the complex assigning to each cell $\sigma$ and index $\ell$ the $\Lambda$-valued functions on the union of the sets of distinct eigenvalues of $A_{\ell,s}$ for $s\in S_\sigma$. The differential is the alternating sum of restrictions along inclusions of eigenvalue sets.
This identification commutes with any change of coefficient scheme $B'\to B$.
Furthermore, for the framed realization space $X_{\boldsymbol n}$ and the frame-change group $G_{\boldsymbol n}$ of Chapter 6, equivariance of primitive endomorphisms implies that this complex descends to a complex on the quotient stack $[X_{\boldsymbol n}/G_{\boldsymbol n}]$.

**Proof.**
Stalks and base change are obtained by applying Lemma D.6 to each $P_{\sigma,\ell}$ and taking the finite direct sum. The eigenvalue set is the root set of the characteristic polynomial, read once per distinct value at a geometric point with nilpotent thickenings and multiplicities removed. Naturality of restriction in the lemma also yields commutativity with the differential.

We now construct the descent explicitly. Under a frame change $g=(g_r)_r$ following the right action in Equation (6.4), the primitive expression transforms as $A_{\ell,s}\mapsto g_r^{-1}A_{\ell,s}g_r$.
Since $\det(z1-g_r^{-1}Ag_r)=\det(z1-A)$, the two pulled-back polynomials agree on the action diagram $G_{\boldsymbol n}\times X_{\boldsymbol n}\rightrightarrows X_{\boldsymbol n}$. Isomorphisms preserving the root coordinate $z$ as the identity are determined on each root scheme and each face immersion, and their compositions match group multiplication.

A test morphism $T\to[X_{\boldsymbol n}/G_{\boldsymbol n}]$ to the quotient stack represents a realization over $T$ together with its frame torsor. From the finite locally free modules and primitive operations over $T$, we directly form $P_{\sigma,\ell,T}$ and the finite $T$-scheme $Z_{\sigma,\ell,T}$ by the same formula. Over a frame, this coincides with the pullback of the root scheme above, and changing the frame leaves the coefficients of the polynomial unchanged. Thus the finite algebra $\mathcal O_T[z]/(P_{\sigma,\ell,T})$ and its immersions are compatible with test morphisms.
Taking pushforwards of constant sheaves on the étale site of each $T$ and using the isomorphism of Lemma D.6 for any change of test morphism, we obtain comparison isomorphisms compatible with identities and composition that preserve gluing of sections over étale covers. This defines a complex of sheaves on the site of the quotient stack given by smooth test schemes and étale coverings. Its pullback to $X_{\boldsymbol n}$ is the original complex, yielding the required descent. □

The case of scalar readouts is included in the same theorem as $1\times 1$ endomorphisms. The condition for a general primitive readout to descend while keeping its target space fixed is that the readout be invariant under frame changes. For example, the $(1,1)$-entry $A_{11}$ of a $2\times 2$ matrix changes from $0$ to $1$ on $\mathrm{diag}(0,1)$ when the two basis vectors are swapped. Therefore, to use this entry as a readout into the same target $\mathbb A^1$, one must retain either the frame, or a designated vector $v$ and covector $\varphi$ and read $\varphi(Av)$. In the latter case, transporting all three simultaneously yields an invariant. If the target space also moves, one must include its transport isomorphisms and their composition conditions on triple overlaps in the presentation data.

## D.6 Monodromy and Selection of Distinct Roots

The root diagnostic sheaf does not require choosing an ordering of the roots. Reading a single named eigenvalue requires, in addition, a selection of a root.

**Proposition D.9 (Global Root Selection).**
Let $U$ be a connected base with a geometric basepoint, and let $Z_U\to U$ be the finite root scheme of a monic polynomial over $U$. Suppose we are given a finite étale morphism $R\to U$ and a closed immersion $R\hookrightarrow Z_U$ over $U$ defined by a nilpotent ideal, whose geometric fibers have $r$ points. If $Z_U$ itself is finite étale, take $R=Z_U$. Let $E$ be the set of points of $R$ over the geometric basepoint; by a selection of a root here we mean a section of $R$.
With respect to the monodromy action given by permutations of local numberings of the roots, global sections $U\to R$ are in bijection with fixed points of $E$. The pushforward constant sheaf of the roots is the local system associated with the permutation module $\Lambda^E$.

**Proof.**
Take the open and closed subscheme of $R^r_U$ parameterizing orderings of the $r$ distinct roots without repetition, obtaining a finite étale surjection $W\to U$ of numberings. This is a torsor under the symmetric group $\mathfrak S_r$, and over $W$ the scheme $R$ splits into $r$ sections.
Choose a connected component $W_0$ of $W$ and a geometric basepoint over it. The image of an open and closed subscheme of a finite étale scheme is open and closed; since $U$ is connected, any nonempty such subscheme has positive constant degree. Hence $W$ decomposes into finitely many open and closed connected components, each covering $U$.
Let $\Gamma\subseteq\mathfrak S_r$ be the subgroup of permutations preserving $W_0$; then $W_0\times_U W_0$ splits into the graphs of the action of $\Gamma$. This gives the monodromy action on the set of roots.

By connectedness, a selection of a root over $W_0$ is a constant choice of a single index $i$. The condition that it glue to $U$ is that $\gamma i=i$ on overlaps for all $\gamma\in\Gamma$. This establishes the bijection with fixed points. Because function values are pulled back along permutations of indices, the transition maps of the pushforward sheaf are precisely the permutation action on $\Lambda^E$. □

Since the closed immersion $R\hookrightarrow Z_U$ induces the same underlying topological space after pullback to any étale test scheme, the pushforwards of the constant sheaf from $R$ and from $Z_U$ coincide. Hence the local system above is also the root diagnostic of $Z_U$. However, we are not identifying all scheme sections inside the nilpotent thickening with sections of $R$. The locus where the discriminant of the polynomial is invertible is a typical case where one can take $R=Z_U$.

Constancy of the number of roots at each geometric point alone does not suffice to obtain this hypothesis. For example, for a field $k$, the polynomial $z^2-\epsilon$ over $U=\mathrm{Spec}\,k[\epsilon]/(\epsilon^2)$ has a single root at the unique geometric point, yet has no global section: indeed, if $(a+b\epsilon)^2=\epsilon$, the constant term forces $a=0$, making the left-hand side zero. In this example, one cannot take a finite étale $R$ representing that single root as a closed subscheme as above.

**Example D.10 (Two Split Roots vs. Two Exchanged Roots).**
Let $k$ be a field of characteristic other than $2$, and set $U=\mathrm{Spec}\,k[t,t^{-1}]$. The two roots of the polynomial $z(z-t)$ are the global sections $0$ and $t$, so the monodromy is trivial.
On the other hand, the root scheme of $z^2-t$ is $\mathrm{Spec}\,k[z,z^{-1}]\to U$, $t\mapsto z^2$, which is finite étale because the derivative $2z$ is a unit. Since $k[z,z^{-1}]$ is an integral domain, the cover is connected and has nontrivial monodromy exchanging the two roots. If there were a global section, there would be an element $a\in k[t,t^{-1}]$ with $a^2=t$, but taking the $t$-adic valuation would make an even integer equal to $1$, a contradiction. Thus no global selection of a single root exists. Extending both polynomials over $\mathbb A_k^1=\mathrm{Spec}\,k[t]$, the geometric fiber at $t=0$ has only a single distinct root.

When $2$ is invertible in the diagnostic coefficient ring $\Lambda$, the operators $(1+\tau)/2$ and $(1-\tau)/2$ for the swap action $\tau$ are orthogonal idempotents, decomposing the permutation module into the direct sum of its diagonal and antisymmetric parts. Moreover, under any surjection commuting with the swap, averaging any preimage $x$ of an invariant element to $(x+\tau x)/2$ produces an invariant preimage, so taking invariants is exact.
For $\Lambda=\mathbb F_2$, the diagonal and antisymmetric parts coincide. The sum map from the swap module $\mathbb F_2^2$ to $\mathbb F_2$ with trivial action is surjective, yet the image of the invariant submodule $\{(a,a)\}$ is $0$, so the same exactness fails.
When the geometric coefficient field itself has characteristic $2$, $z^2-t$ has only one distinct root at each geometric point, changing the setting of a two-root finite étale cover. The characteristic of the base geometry and the invertibility of $2$ in the diagnostic coefficients are separate conditions.
