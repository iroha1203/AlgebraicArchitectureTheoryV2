---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Appendix C: Relations, Resolutions, Inverse Limits, and Integral Obstructions — AAT Monograph"
heading: "Appendix C: Relations, Resolutions, Inverse Limits, and Integral Obstructions"
eyebrow: "Appendix C"
abstract: "Constructs the homological algebra foundations used in Parts IV and V: conormal modules and cotangent complexes, regular sequences and smoothness, derived tensor products and Tor, countable towers and derived inverse limits, harmonic projections and finite arithmetic repair criteria for integral complexes, lattice volumes and harmonic regulators, integral periods, tensor intersection increments, Fitting ideals, and Henselian simple-root lifting."
description: "Homological constructions for AAT: cotangent complexes, Tor, derived inverse limits, integral harmonic regulators, Fitting ideals, and Henselian lifting."
order: 118
llmsLabel: "AAT Appendix C: Homological Constructions"
sourcePath: "docs/aat/algebraic_geometric_theory/appendix_c_homological_constructions.md"
---

This appendix constructs the low-degree obstruction groups and comparisons used in Part IV, the integral repair criteria and regulators used in Part V, and the intersection increments under base change. We adopt cohomological grading for complexes, placing the $j$-th term of an ordinary free resolution in degree $-j$. A morphism of complexes inducing isomorphisms on all cohomology groups is called a **quasi-isomorphism**.

## C.1 Relation Modules and the Cotangent Complex

For any commutative ring $k$ and small index set $\Lambda$, let $I$ be the kernel of a surjection from a polynomial ring $P=k[x_\lambda\mid\lambda\in\Lambda]\twoheadrightarrow A$. The module of differentials $\Omega_{P/k}$ representing derivations is the free $P$-module with basis $dx_\lambda$, with differential $df=\sum_\lambda(\partial f/\partial x_\lambda)dx_\lambda$ (this sum is finite since each polynomial involves only finitely many variables). By the Leibniz rule, $d(I^2)\subseteq I\Omega_{P/k}$, which defines a two-term complex placed in degrees $-1$ and $0$:

**Equation (C.1)**

```math
N_{A/k}=[I/I^2\xrightarrow d\Omega_{P/k}\otimes_PA]
```

The full cotangent complex $L_{A/k}$ is defined as the normalized complex of $\Omega_{P_\bullet/k}\otimes_{P_\bullet}A$ for the standard simplicial resolution $P_0=k[A],\ P_1=k[k[A]],\ \ldots$ iterating the free polynomial algebra on the underlying set, placing simplicial degree $j$ in cohomological degree $-j$. Here the face maps are the evaluation maps between adjacent free algebras, and the degeneracy maps are the insertions into free generators. The augmented simplicial set admits an extra degeneracy sending each element to the free generator of its name, which provides a contraction of the resolution.

In each simplicial degree, $\Omega_{P_j/k}\otimes_{P_j}A$ is a free $A$-module. Since normalization splits off the degenerate subcomplex as a direct summand, each term of the resulting full complex $L_{A/k}$ is a direct summand of a free module, hence projective. For a complex in the first variable, we define $\mathrm{Ext}^i_A(L_{A/k},M):=H^i(\mathbf R\mathrm{Hom}_A(L_{A/k},M[0]))$. Using this bounded-above projective complex, the derived $\mathrm{Hom}$ can be computed by the ordinary $\mathrm{Hom}$ complex.

In the main text, we use the following three standard comparison results for the full cotangent complex:

1. For any small polynomial presentation, there is a natural derived isomorphism $N_{A/k}\simeq\tau_{\ge-1}L_{A/k}$. Here the canonical truncation $\tau_{\ge-1}$ quotients the degree $-1$ term by the image of the differential from degree $-2$ and kills all lower-degree terms (it does not identify the degree $-1$ term of the normalized complex itself with $I/I^2$).
2. For a polynomial $k$-algebra $B$, regardless of the number of variables, $L_{B/k}\simeq\Omega_{B/k}[0]$.
3. For any composition of ring homomorphisms $k\to B\to A$, there is a transitivity triangle

   ```math
   L_{B/k}\otimes_B^{\mathbf L}A\longrightarrow L_{A/k}\longrightarrow L_{A/B}
    \longrightarrow (L_{B/k}\otimes_B^{\mathbf L}A)[1].
   ```

The low-degree derived $\mathrm{Hom}$ computations and comparisons between presentations used in Part IV (Chapters 12 and 13) can be proved directly by module-theoretic calculations as follows.

**Lemma C.1 (Two degrees needed for lifting and presentation comparison).**
For any $A$-module $M$, the following hold:

```math
\mathop{\mathrm{Ext}}\nolimits^0_A(L_{A/k},M)=\mathop{\mathrm{Der}}\nolimits_k(A,M),\qquad
\mathop{\mathrm{Ext}}\nolimits^1_A(L_{A/k},M)=
\mathop{\mathrm{coker}}\nolimits\bigl(\mathop{\mathrm{Hom}}\nolimits_A(\Omega_{P/k}\otimes_PA,M)
 \to\mathop{\mathrm{Hom}}\nolimits_A(I/I^2,M)\bigr).
```

**Proof.**
First, take a free $A$-module resolution $\cdots\to F_1\to F_0\to I/I^2\to0$ of $I/I^2$, and splice its end to the degree $0$ free module $\Omega_{P/k}\otimes_PA$ of Equation (C.1). In the $\mathrm{Hom}$ complex from this free complex to $M$, a degree $1$ cocycle is a map $F_0\to M$ annihilating $F_1$, i.e., an $A$-linear map $I/I^2\to M$, and the image of the differential from degree $0$ is the image of $\mathop{\mathrm{Hom}}\nolimits_A(\Omega_{P/k}\otimes_PA,M)\to\mathop{\mathrm{Hom}}\nolimits_A(I/I^2,M)$. Moreover, the degree $0$ kernel consists of $k$-derivations annihilating $I$, i.e., $\mathop{\mathrm{Der}}\nolimits_k(A,M)$. Since the difference between the full cotangent complex $L_{A/k}$ and its truncation $N_{A/k}\simeq\tau_{\ge-1}L_{A/k}$ is concentrated in degrees $\le -2$, it contributes only to degrees $\ge 2$ in the derived $\mathrm{Hom}$ into the module $M[0]$ placed in degree $0$. Thus this computation yields the formulas in degrees $0$ and $1$.

Next, we directly construct the comparison between two polynomial presentations $P\twoheadrightarrow A$ and $Q\twoheadrightarrow A$. Lifting the generators of $P$ to $Q$ gives a $k$-algebra morphism $\varphi:P\to Q$ over $A$, which induces a map of conormal modules $I/I^2\to J/J^2$ (where $J=\ker(Q\to A)$) and a map of modules of differentials, hence a morphism of the two-term complexes $N_{A/k}$. For another lift $\psi:P\to Q$, set
$D(p)=[\varphi(p)-\psi(p)]\in J/J^2$.
Since the extra product term $(\varphi(p)-\psi(p))(\varphi(q)-\psi(q))$ lies in $J^2$, $D:P\to J/J^2$ is a $k$-derivation and induces an $A$-linear map $h:\Omega_{P/k}\otimes_PA\to J/J^2$. The difference between the two induced morphisms is $hd_P$ in degree $-1$ and $d_Qh$ in degree $0$, so the two are linked by a chain homotopy of module complexes. Choosing a presentation morphism in the opposite direction similarly, both compositions are chain homotopic to the identity, yielding a homotopy equivalence between the presentations.

Furthermore, for a square-zero extension $R'\to R$, if we choose an ambient lift $P\to R'$ by composing an ambient lift $Q\to R'$ with $\varphi$, then the residual transforms as $r_P=r_Q\bar\varphi$. Since differences in the choice of ambient lifts are absorbed into the image of the differential, the designated obstruction class of Theorem 12.2 also corresponds accurately under presentation comparison. Note that this argument does not treat the difference of algebra morphisms as another algebra morphism; instead, it converts the difference into a derivation into the conormal module $J/J^2$ (a square-zero ideal in the quotient ring $Q/J^2$) and then uses it as a chain homotopy of module complexes. □

## C.2 Regular Sequences and Smoothness

A sequence of elements $f_1,\ldots,f_r$ in a ring $B$ is a **regular sequence** if each $f_i$ is a non-zerodivisor on the quotient ring $B/(f_1,\ldots,f_{i-1})$ and the final quotient ring $B/(f_1,\ldots,f_r)$ is nonzero. For local statements, this condition is imposed on the local ring at the point of interest.

**Lemma C.2 (Local criterion at a rational point).**
At a rational point $x$ of a finite-type scheme $X$ over a perfect field $k$, smoothness at $x$ is equivalent to regularity of the local ring $\mathcal O_{X,x}$, i.e.,
$\dim_k\mathfrak m/\mathfrak m^2=\dim\mathcal O_{X,x}$.
Moreover, the quotient of the local ring of an $n$-variable polynomial ring at a rational point by a regular sequence of length $r$ has dimension $n-r$.

**Algebraic content of the proof.**
The local ring of the polynomial ring $k[x_1,\ldots,x_n]$ at a rational point $x$ is a regular local ring of dimension $n$ with regular system of parameters $x_i-x_i(x)$. A regular local ring is Cohen–Macaulay, and quotienting by each element of a regular sequence decreases both the depth and the Krull dimension by $1$. This follows inductively from the short exact sequence of multiplication by a non-zerodivisor and the dimension theorem for local rings, so the quotient by a regular sequence of length $r$ has dimension $n-r$.

At a rational point of a finite-type $k$-algebra $A$, the universal property of the module of differentials gives an isomorphism $\Omega_{A/k}\otimes_Ak\cong\mathfrak m/\mathfrak m^2$. Over a perfect field, a regular local ring of a finite-type algebra is geometrically regular, which gives the local criterion for smoothness (here we use the standard theorem of commutative algebra asserting the equivalence of geometric regularity and smoothness for finite-type algebras over a field).

In the complete-intersection case of Chapter 12, sufficiency can also be verified directly: if a Jacobian minor of rank $r$ is invertible at $x$, then any square-zero residual in a neighborhood can be eliminated by correcting the corresponding $r$ variables. This yields a standard smooth presentation of finite presentation, with the remaining $n-r$ variables as free parameters. Conversely, at a smooth point, first-order deformations of local parameters are linearly independent of that dimension, so the tangent space dimension equals the dimension of the local ring, and the rank of the Jacobian matrix is precisely $r$. □

## C.3 Derived Tensor Products and Tor

A free resolution of a $B$-module $N$ can be constructed by taking a surjection from the free $B$-module generated by all elements of $N$ and iterating the same operation on its kernel. A comparison morphism between two free resolutions can be constructed inductively by lifting the images of free generators along the surjections; the difference between any two comparison morphisms lands in the image of the next differential at each stage, so the same lifting yields a chain homotopy. Hence the derived isomorphism type and homology groups of the complex $F_\bullet\otimes_BM$ formed from a free resolution $F_\bullet\to N$ are independent of the choice of resolution. We define its $j$-th homology group to be $\mathop{\mathrm{Tor}}\nolimits^B_j(N,M)$. Lifting a short exact sequence to free resolutions and taking the mapping cone yields the corresponding long exact sequence for Tor, and when tensoring with a flat module $M$, exactness of the original resolution is preserved, so all positive-degree Tor groups vanish.

When one wishes to retain the algebra structure in the derived tensor product of two quotient algebras, one uses a free simplicial $B$-algebra resolution and tensors each level with the other quotient algebra, preserving multiplication and unit. Since the polynomial algebra at each level is $B$-free and each module of the normalized complex is a direct summand of it, the homology of the underlying complex agrees completely with the Tor computation via free module resolutions above. Thus the computations using free module resolutions in Chapter 12 directly compute the cohomology of this algebraic intersection.

**Lemma C.3 (Regular sequences and the Koszul complex).**
If a sequence of elements $f_1,\ldots,f_r$ in a ring $B$ consists successively of non-zerodivisors on a $B$-module $M$, then all positive-degree homology groups of the Koszul complex $K_\bullet(f_1,\ldots,f_r)\otimes_BM$ vanish, and its degree $0$ homology is $M/(f_1,\ldots,f_r)M$.

**Proof.**
For length $r=1$, the complex is the two-term complex $[M\xrightarrow{f_1}M]$, and the claim follows immediately from the injectivity of multiplication by $f_1$. For general length $r$, the Koszul complex $K_\bullet(f_1,\ldots,f_r)\otimes_BM$ is expressed as the mapping cone of multiplication by $f_r$ on the length $r-1$ complex $K_\bullet(f_1,\ldots,f_{r-1})\otimes_BM$. By the inductive hypothesis, the homology of the length $r-1$ complex is concentrated in degree $0$, where it equals the quotient module $M/(f_1,\ldots,f_{r-1})M$; the conclusion then follows from the homology long exact sequence of the mapping cone and the injectivity of multiplication by $f_r$ on that quotient module. □

## C.4 Countable Towers and Derived Inverse Limits

For a countable tower of modules $(M_n,r_n)$ (with transition maps $r_n:M_{n+1}\to M_n$), the inverse limit $\lim M_n$ is the kernel of the shift-difference map
$\Phi:\prod_{n\ge0}M_n\to\prod_{n\ge0}M_n,\quad \Phi(x)_n=x_n-r_nx_{n+1}$,
and its cokernel is defined as $\lim^1 M_n$. Let us verify that this two-term complex $[\prod M_n\xrightarrow{\Phi}\prod M_n]$ computes the derived inverse limit of a countable tower.

Consider the tower $J$ with $J_n=\prod_{i=0}^n M_i$ at each level and transition maps given by projecting out the last coordinate, and define a morphism of towers $M_n\to J_n$ by $x\mapsto(r_{0,n}x,\ldots,r_{n-1,n}x,x)$. This is an injection of towers, and since all transition maps of $J$ are surjective, $\Phi_J$ is also surjective (i.e., $\lim^1 J_n=0$). Because direct products are exact, this two-term complex of kernel and cokernel induces a long exact sequence from any short exact sequence of towers, and the embedding $M\hookrightarrow J$ effaces degree $1$. By the universal property of derived functors, we therefore identify $H^0=\lim$ and $H^1=\lim^1$. Moreover, because the complex has two terms, no higher derived inverse limits of degree $\ge 2$ arise for countable towers. For a countable tower of complexes, applying this operation in each degree and taking the total complex yields Equation (13.3) of Chapter 13.

Next, we prove the vanishing of $\lim^1$ under the Mittag–Leffler condition. For a Mittag–Leffler tower $(M_n,r_n)$, let $I_n\subseteq M_n$ be the stabilized image from later levels at each $n$. Taking a sufficiently large common later level yields $r_n(I_{n+1})=I_n$, so the subtower $(I_n)$ has all transition maps surjective, and recursive lifting shows that $\Phi_I$ is surjective ($\lim^1 I_n=0$). On the other hand, in the quotient tower $Q_n=M_n/I_n$, the composite transition maps $r_{n,m}:Q_m\to Q_n$ into any fixed level $n$ vanish for all sufficiently large $m$. Hence for any sequence $z=(z_n)\in\prod Q_n$,

```math
x_n=\sum_{m\ge n}r_{n,m}z_m
```

is well-defined as a finite sum for each $n$ and satisfies $x_n-r_nx_{n+1}=z_n$.

Given any $z\in\prod M_n$ in the original tower, map it to the quotient tower $(Q_n)$, solve via the finite sum above, and lift the resulting $x_n\in Q_n$ arbitrarily to $M_n$; the remaining error $z-\Phi(x)$ then lies in the product $\prod I_n$ of the subtower. Since this error can be corrected by a solution in the surjective tower $(I_n)$, the original map $\Phi$ is also surjective, proving $\lim^1 M_n=0$.

Finally, note that the foregoing argument concerns only the stabilized images of cohomology groups in the tower and the vanishing of $\lim^1$. For an individual global object to be uniquely determined by a single finite stage, a separate condition such as injectivity of the restriction map from the inverse limit to that finite stage is required, as seen in Example 13.8 and Proposition 13.9.

## C.5 Harmonic Projection of Integral Complexes and Finite Arithmetic Criteria

Take a bounded cochain complex $C^\bullet$ of finitely generated free $\mathbb Z$-modules with a specified integral basis in each degree. Let $A^\top$ denote the transpose of an integral matrix with respect to this basis, and let $\langle-,-\rangle_0$ denote the standard inner product making the basis orthonormal. One may separately choose any positive-definite inner product; its adjoint is denoted $A^*$ to distinguish it from the transpose. The integers $g_n$ below are always computed using the transpose for the standard inner product.

Write $C_{\mathbb R}$ for the extension to real coefficients, $Z^n=\ker d^n$ for the group of integral cocycles, and $B^n=\mathop{\mathrm{im}}d^{n-1}$ for the image of the integral differential. For the chosen positive-definite inner product, write the harmonic space and harmonic projection as

```math
\mathcal H^n=\ker d^n\cap\ker(d^{n-1})^*,\qquad
h_n:Z^n\longrightarrow\mathcal H^n.
```

By the Hodge decomposition of Chapter 16, $h_n(z)=0$ is equivalent to $z\in\mathop{\mathrm{im}}d^{n-1}_{\mathbb R}$ and is independent of the choice of inner product. Row reduction over $\mathbb Q$ of a linear system with an integral matrix shows that whenever a real solution exists, a rational solution also exists. Hence this condition is also equivalent to $[z]\in H^n(C)$ being a torsion element.

**Lemma C.4 (Denominator and torsion bound via an integral polynomial).**
Set $A=d^{n-1}$ and $r=\mathop{\mathrm{rank}}_{\mathbb Q}A$, and write $\det'$ for the product of nonzero eigenvalues (with the empty product equal to $1$). Define

```math
g_n=\det'(A^\top A)\in\mathbb Z_{>0}.
```

From any integral cocycle $z$ with $h_n(z)=0$, one can construct an integral element $u$ satisfying $Au=g_nz$ by an integral polynomial in the matrices. Consequently, $u/g_n$ is a rational repair whose reduced denominators in every coordinate divide $g_n$. Moreover, $g_n\mathop{\mathrm{Tor}}\nolimits H^n(C)=0$. Under the standard inner product, this rational repair is the minimum-norm solution of $Aa=z$.

**Proof.**
If $r=0$, then $A=0$ and by hypothesis $z=0$, so we may take $u=0$. Assume now $r>0$. The nonzero eigenvalues of $P=AA^\top$ coincide with those of $A^\top A$ including multiplicities: indeed, between the eigenspaces for a positive eigenvalue $\lambda$, $A$ and $\lambda^{-1}A^\top$ are mutually inverse. Write the integral characteristic polynomial as

```math
\det(tI-P)=t^{b-r}p(t),\qquad
p(t)=t^r+a_{r-1}t^{r-1}+\cdots+a_1t+a_0,
\qquad a_0=(-1)^rg_n,
```

where $b=\mathop{\mathrm{rank}}\nolimits_{\mathbb Z}C^n$. Since $P$ is a positive-semidefinite real symmetric matrix, $g_n$ is a positive integer. The integral polynomial

```math
Q(t)=(-1)^{r+1}\frac{p(t)-a_0}{t}
```

satisfies $PQ(P)=g_nI$ on $\mathop{\mathrm{im}}A$. Setting $u=A^\top Q(P)z$, we have $Au=g_nz$ and $u$ is integral. Since $u/g_n$ lies in $\mathop{\mathrm{im}}A^\top=(\ker A)^\perp$, it is orthogonal to $\ker A$ (the difference from any other solution) and therefore minimizes the standard norm. Because every torsion class has an integral cocycle representative satisfying $h_n(z)=0$, the same identity also shows that multiplying that class by $g_n$ annihilates it. □

**Theorem C.5 (Integral repair criterion via finitely many prime powers).**
For any integral cocycle $z\in Z^n$, the following are equivalent:

```math
\begin{aligned}
&\exists a\in C^{n-1},\quad d^{n-1}a=z;\\
&h_n(z)=0\quad\text{and}\quad
[z\bmod p^\alpha]=0\in H^n(C\otimes\mathbb Z/p^\alpha\mathbb Z)
\quad(\forall p^\alpha\parallel g_n).
\end{aligned}
```

Here $p^\alpha\parallel g_n$ means $\alpha>0$, $p^\alpha\mid g_n$, and $p^{\alpha+1}\nmid g_n$. When $g_n=1$, the prime-power condition is vacuous.

**Proof.**
Necessity follows by mapping an integral repair to the reals and to each quotient ring. Conversely, from vanishing at each prime power, choose elements satisfying $Aa_p\equiv z\pmod{p^\alpha}$. Applying the Chinese Remainder Theorem coordinatewise yields an integral element $a$ such that $Aa\equiv z\pmod{g_n}$ (if $g_n=1$, set $a=0$). Thus we can write

```math
z-Aa=g_n y\qquad(y\in C^n).
```

Since $d^nz=d^nAa=0$ and $C^{n+1}$ is torsion-free, $d^ny=0$. Taking the real harmonic projection gives $g_n h_n(y)=h_n(z)=0$, hence $h_n(y)=0$, so Lemma C.4 constructs an integral element $v$ with $Av=g_ny$. Therefore $A(a+v)=z$ gives the desired integral repair. Beyond existence, this proof reconstructs an actual integral solution from the solutions of the congruence equations. □

The set of primes is a finite test set obtained from the fixed matrix. The mere fact that a prime divides $g_n$ does not imply that a torsion class at that prime actually exists. For example, for $A=(1,1)^\top$, we have $g_n=2$, whereas the image is saturated and the cokernel is free.

## C.6 Lattice Volumes, Regulators, and Laplacians

The covolume $\mathop{\mathrm{vol}}\nolimits(L)$ of a full lattice $L$ in a positive-definite inner product space is the positive square root of the Gram determinant of a lattice basis (taken to be $1$ in dimension zero). A subgroup $L'\subseteq L$ is called **saturated** if $mx\in L'$ with $m\ne0$ implies $x\in L'$. A saturated subgroup of a finitely generated free abelian group can be extended to an integral basis. This follows from diagonalizing an integral matrix by elementary row and column operations via the Euclidean algorithm: repeatedly choosing the smallest nonzero entry as pivot to reduce remainders and removing rows and columns once remainders vanish yields a diagonal form. Saturation corresponds to all nonzero diagonal entries in the quotient being units.

**Lemma C.6 (Orthogonal projection and lattice volumes).**
Let $L\subseteq V$ be a full lattice, $M\subseteq L$ a saturated sublattice, and $W=M\otimes\mathbb R$. Then the image $\pi L$ under the orthogonal projection $\pi:V\to W^\perp$ is a full lattice, and

```math
\mathop{\mathrm{vol}}\nolimits(L)=\mathop{\mathrm{vol}}\nolimits(M)\mathop{\mathrm{vol}}\nolimits(\pi L).
```

Moreover, for any finite-index sublattice $M'\subseteq M$ with the same real linear span, $\mathop{\mathrm{vol}}\nolimits(M')=[M:M']\mathop{\mathrm{vol}}\nolimits(M)$.

**Proof.**
Extend an integral basis of $M$ to an integral basis of $L$. Written in an orthonormal basis of $W\oplus W^\perp$, this basis matrix is block upper triangular, and its lower columns form a basis of $\pi L$. Taking absolute values of determinants gives the product formula. For finite index, the absolute value of the determinant of the change-of-basis matrix between integral bases equals the index, which is verified as the product of diagonal entries using the same integral diagonalization. □

In the following theorem, $d^*$ and the Laplacian are taken with respect to any specified positive-definite inner product, while the torsion groups are those of the original integral complex.

**Theorem C.7 (Product formula for torsion and harmonic regulators).**
Assume $C^n=0$ for $n<0$ and $n>m$, and set

```math
\begin{gathered}
\Delta_n=d^{n-1}(d^{n-1})^*+(d^n)^*d^n,\qquad
\eta_n=\det'((d^n)^*d^n),\\
T^n=\mathop{\mathrm{Tor}}\nolimits H^n(C),\quad t_n=|T^n|,\quad
\nu_n=\mathop{\mathrm{vol}}\nolimits(C^n),\quad
R_n=\mathop{\mathrm{vol}}\nolimits_{\mathcal H^n}(h_n(Z^n)).
\end{gathered}
```

We call $R_n$ the **harmonic regulator**. Set $\eta_n,t_n,R_n,\nu_n=1$ outside the range. Then

```math
\det'(\Delta_n)=\eta_{n-1}\eta_n,
\qquad
\prod_{n=0}^m\det'(\Delta_n)^{(-1)^{n+1}n}
=\prod_{n=0}^m R_n^{2(-1)^n}
 \prod_{n=1}^m t_n^{2(-1)^{n-1}}
 \prod_{n=0}^m\nu_n^{2(-1)^{n+1}}.
```

When the specified integral basis is orthonormal, $\nu_n=1$ and the last product drops out; in this case each $\eta_n$ and $\det'(\Delta_n)$ is a positive integer.

**Proof.**
Set $B^n_{\mathrm{sat}}=(B^n\otimes\mathbb R)\cap C^n$ and $b_n=\mathop{\mathrm{vol}}\nolimits(B^n_{\mathrm{sat}})$. Then $B^n_{\mathrm{sat}}\subseteq Z^n$ and $B^n_{\mathrm{sat}}/B^n=T^n$. Indeed, the torsion elements of $Z^n/B^n$ are those with a nonzero integer multiple in $B^n$, which by rational row reduction of an integral matrix are precisely the integral elements in $B^n\otimes\mathbb R$.

Now $B^n_{\mathrm{sat}}$ is a saturated sublattice of $Z^n$ whose orthogonal complement is $\mathcal H^n$. By Lemma C.6,

```math
\mathop{\mathrm{vol}}\nolimits(Z^n)=b_nR_n,\qquad
\mathop{\mathrm{vol}}\nolimits(B^{n+1})=t_{n+1}b_{n+1},\qquad
\mathop{\mathrm{vol}}\nolimits(\pi_{(Z^n_{\mathbb R})^\perp}C^n)
=\frac{\nu_n}{b_nR_n}.
```

The restriction $d^n:(Z^n_{\mathbb R})^\perp\to B^{n+1}_{\mathbb R}$ is an isomorphism multiplying volumes by $\sqrt{\eta_n}$, because the Gram determinant of its matrix in orthonormal bases of both spaces is the product of the nonzero eigenvalues of $(d^n)^*d^n$. Therefore,

```math
\eta_n=\frac{t_{n+1}^2b_n^2R_n^2b_{n+1}^2}{\nu_n^2}.
```

On the three direct summands of the Hodge orthogonal decomposition, $\Delta_n$ acts as $d^{n-1}(d^{n-1})^*$, $0$, and $(d^n)^*d^n$, respectively. Hence the product of its nonzero eigenvalues is $\eta_{n-1}\eta_n$. Substituting this into the left-hand side of the theorem gives each $\eta_n$ the exponent $(-1)^n$. Substituting the volume formula above and taking the alternating product causes the exponents of $b_n$ to cancel between adjacent terms, yielding the stated formula. Since $T^0=0$, we have $t_0=1$. Any general bounded complex can be shifted in degree to apply this formula. □

For the standard inner product, the same calculation gives for the integer of Lemma C.4:

```math
g_n=t_n^2\mathop{\mathrm{vol}}\nolimits(B^n_{\mathrm{sat}})^2
             \mathop{\mathrm{vol}}\nolimits(Z^{n-1})^2.
```

The last two factors are Gram determinants of integral bases and hence positive integers. Therefore $t_n^2\mid g_n$, and in particular $|T^n|\le\sqrt{g_n}$, providing an upper bound on the order of the torsion group in addition to the annihilating integer of Lemma C.4.

**Example C.8 (Two normalization checks).**
Place the two-term complex $[\mathbb Z\xrightarrow{m}\mathbb Z]$ in degrees $0$ and $1$, with $m\ne0$. For the standard inner product, both Laplacians are $m^2$, the harmonic spaces vanish, and $T^1=\mathbb Z/m\mathbb Z$. Hence both sides of Theorem C.7 equal $m^2$.

For an oriented triangle with no face, let $d^0(x_0,x_1,x_2)=(x_1-x_0,x_2-x_1,x_0-x_2)$. The squared nonzero singular values are $3,3$, so $\eta_0=9$. The harmonic lattice of integral $H^0$ is $\mathbb Z(1,1,1)$ and the projected lattice of integral $H^1$ is $\frac13\mathbb Z(1,1,1)$, giving $R_0=\sqrt3$, $R_1=1/\sqrt3$, and no torsion. Both sides equal $9=R_0^2/R_1^2$. In this example, while $g_1=9$ gives an upper bound, the reduced denominators appearing in the minimum-norm solution are at most $3$; equality in the bound is not asserted.

## C.7 Integral Periods and Lower Bounds on Nonzero Harmonic Norms

Let the dual integral chain complex be $C_n^\vee=\mathop{\mathrm{Hom}}\nolimits_{\mathbb Z}(C^n,\mathbb Z)$ with differential given by precomposition $\partial_n=(d^{n-1})^\vee$. The period of a dual cycle $c$ and a cocycle $z$ of degree $n$ is the integer $c(z)$.

**Proposition C.9 (Quantitative separation via periods).**
Choose cycles $c_1,\ldots,c_\beta$ representing an integral basis of $H_n(C^\vee)/\mathop{\mathrm{Tor}}\nolimits$. When $\beta>0$, set $L=\max_i\|c_i\|_*$ using the dual norm of the chosen inner product. Every integral cocycle $z$ satisfies

```math
h_n(z)=0\quad\text{or}\quad\|h_n(z)\|\ge L^{-1}.
```

When $\beta=0$, every $h_n(z)$ is zero.

**Proof.**
Since dual cycles annihilate the image of the differential, $c_i(z)=c_i(h_n(z))$. Over the reals, evaluation of cycles on cocycles gives a perfect pairing between cohomology and dual homology. To verify this directly, extend any linear functional on $Z^n_{\mathbb R}$ vanishing on $B^n_{\mathbb R}$ to $C^n_{\mathbb R}$; any such extension is a dual cycle, and the difference of two extensions with the same restriction lies in the image of $(d^n)^\vee$. Moreover, since the kernel of an integral matrix has a rational basis, clearing denominators shows that integral cycles span the real cycle space, so a basis of the free part of integral homology becomes a basis of homology after extending scalars to $\mathbb R$.

Hence if $h_n(z)\ne0$, then for some $i$ the integer $c_i(z)$ is nonzero. By the dual norm inequality,

```math
1\le |c_i(z)|=|c_i(h_n(z))|
 \le\|c_i\|_*\|h_n(z)\|\le L\|h_n(z)\|.
```

When $\beta=0$, the same perfection shows that the harmonic space is zero. □

## C.8 Intersection Increments After Tensoring

**Proposition C.10 (Intersection increments and the connecting map of Tor).**
Let $R\to S$ be a homomorphism of commutative rings, $M$ an $R$-module, and $U,V\subseteq M$ submodules. Write $M_S=S\otimes_R M$, and let $U_S,V_S,(U\cap V)_S$ denote their respective tensor images inside $M_S$. Setting $B=M/U\oplus M/V$ and $Q=M/(U+V)$, there is a natural isomorphism

```math
\frac{U_S\cap V_S}{(U\cap V)_S}
\cong
\mathop{\mathrm{coker}}\nolimits\left(
\mathop{\mathrm{Tor}}\nolimits_1^R(S,B)\longrightarrow
\mathop{\mathrm{Tor}}\nolimits_1^R(S,Q)\right),
```

where the map between Tor groups is induced by $B\to Q$, $([x]_U,[y]_V)\mapsto[x-y]_{U+V}$.

**Proof.**
Set $A=M/(U\cap V)$ and consider the sequence formed by the diagonal and difference maps:

```math
0\longrightarrow A\xrightarrow{i}B\xrightarrow{p}Q\longrightarrow0,
\qquad i([m])=([m]_U,[m]_V).
```

The diagonal map from $M$ to $B$ has kernel $U\cap V$, so the induced map $i$ from $M/(U\cap V)$ is injective. If $p([x],[y])=0$, then $x-y=u+v$ for some $u\in U,v\in V$, so $m=x-u=y+v$ satisfies $i([m])=([x],[y])$. Surjectivity of $p$ is seen by taking $([x],0)$. Hence the sequence is short exact.

Let $\partial$ be the connecting homomorphism obtained using a free resolution as in Section C.3; the relevant portion of the exact sequence is

```math
\mathop{\mathrm{Tor}}\nolimits_1^R(S,B)\longrightarrow
\mathop{\mathrm{Tor}}\nolimits_1^R(S,Q)\xrightarrow{\partial}
 S\otimes_R A\xrightarrow{1\otimes i}S\otimes_R B.
```

Explicitly, take a free resolution $P_\bullet\to S$ of $S$ and lift a cycle $z\in P_1\otimes Q$ to $\widetilde z\in P_1\otimes B$. Then $d\widetilde z$ lies in the image of $P_0\otimes A$, so we take its unique preimage $a$ and set $\partial[z]=[a]\in S\otimes A=H_0(P_\bullet\otimes A)$. Differences in the lift lie in $P_1\otimes A$ and differences in the cycle representative are differentials from $P_2\otimes Q$; lifting each similarly changes $[a]$ by a boundary. From this construction, $\ker\partial$ is the image of $H_1(P_\bullet\otimes B)$ and $\mathrm{im}\partial=\ker(1\otimes i)$.

By right exactness of the tensor product,

```math
S\otimes_R A=M_S/(U\cap V)_S,\qquad
S\otimes_R B=M_S/U_S\oplus M_S/V_S,
```

and $1\otimes i$ maps an element to its pair of residue classes. Its kernel is precisely $(U_S\cap V_S)/(U\cap V)_S$, so the first isomorphism theorem yields the stated isomorphism. For morphisms of modules $M$ preserving the submodules, the diagonal, difference, and connecting maps of resolutions all commute, so this isomorphism is natural. □

## C.9 Fitting Ideals and Lifting Simple Roots

**Lemma C.11 (Fitting ideals from a finite presentation).**
For a finitely presented module $M$ over a commutative ring $R$, choose a presentation $R^a\xrightarrow D R^b\to M\to0$. For $i\ge0$, define $\operatorname{Fitt}_i(M)$ to be the ideal generated by the $(b-i)\times(b-i)$ minors of $D$, with the convention that this ideal is the whole ring if $b-i\le0$ and the zero ideal if $b-i$ exceeds the number of rows or columns. This ideal is independent of the presentation, and for any ring homomorphism $R\to R'$,

```math
\operatorname{Fitt}_i(M\otimes_RR')
   =\operatorname{Fitt}_i(M)R'.
```

**Proof.**
Invertible row and column operations send minors to linear combinations of minors of the same size, and since they are invertible, they do not change the generated ideal. Adding a linear combination of existing relations as a new column leaves the ideal unchanged by multilinearity of the determinant in columns. Adding a new generator together with a single relation expressing it in terms of the old generators transforms the matrix, after row and column operations, to $\operatorname{diag}(D,1)$. The ideal of $(b+1-i)$-minors of this matrix is generated by the $(b-i)$-minors and $(b+1-i)$-minors of $D$; since the latter are contained in the ideal of the former by cofactor expansion, the ideal is unchanged. The same conclusion holds under the degree conventions above.

To compare two finite presentations, first combine both finite generating sets and add relations expressing the newly added generators in terms of the original ones. Once we have surjections from the same free module onto $M$, both relation families generate the same kernel, so we may add one set of relations as linear combinations of the other and then delete the redundant relations. This proves presentation independence. Finally, by right exactness of the tensor product, $D\otimes_RR'$ is a presentation matrix after base change, and its minors are the images of the original minors. □

We also fix the local ring property used for lifting simple roots. In this book, a local ring $(R,\mathfrak m)$ is called a **Henselian local ring** if it satisfies the simple-root lifting property: for every finite square polynomial system $F=(F_1,\ldots,F_r)\in R[z_1,\ldots,z_r]^r$ and every root $\bar a$ over the residue field with $\det J_F(\bar a)\ne0$, there exists a root $a\in R^r$ reducing to $\bar a$. We next prove the uniqueness of such a root and that complete local rings have this property.

**Lemma C.12 (Uniqueness of simple roots and complete local rings).**
Over any local ring, there is at most one root lifting a simple residue root as above. Moreover, any local ring for which the natural map $R\to\varprojlim_nR/\mathfrak m^n$ is an isomorphism is a Henselian local ring.

**Proof.**
For two roots $a,b$ with the same residue image, expanding the difference of each monomial in the polynomials yields a matrix $H$ such that

```math
F(a)-F(b)=H(a,b)(a-b),\qquad
 H(a,b)\bmod\mathfrak m=J_F(\bar a).
```

Since the determinant of the right-hand side is nonzero in the residue field, $H$ is invertible, and hence $a=b$.

Next, assume completeness and start from an arbitrary lift $a_0$ of $\bar a$. Each $a_n$ has residue image $\bar a$, so $J_F(a_n)$ is invertible. Define the Newton sequence by

```math
a_{n+1}=a_n-J_F(a_n)^{-1}F(a_n).
```

If $F(a_n)\in(\mathfrak m^{2^n})^r$, then the correction lies in the same power, and expanding the polynomials cancels the linear term, yielding $F(a_{n+1})\in(\mathfrak m^{2^{n+1}})^r$. Since the initial residual lies in $\mathfrak m$, induction applies. The sequence is eventually constant in each $R/\mathfrak m^q$, so by the isomorphism with the inverse limit it has a limit $a\in R^r$. Polynomial evaluation commutes with the projections to each residue ring, so $F(a)$ lies in every $\mathfrak m^q$. By separatedness, $F(a)=0$. □


[Overall Structure](../) · [Part IV](../)
