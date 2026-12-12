---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 11: Relative Repairs — Ariadne — AAT Monograph"
heading: "Chapter 11: Relative Repairs — Ariadne"
eyebrow: "Part IV · Chapter 11"
abstract: "Develops the Ariadne framework for relative repairs with fixed parts and permitted change scopes: cohomological classification of repair groupoids, descent and integration obstructions, once-only local linear generation and strict assembly over arbitrary fields, dual classification of minimal repairable scopes, contextual equivalence, symbolic generation with value updates, internal edge subdivision invariance, affine realizations, homotopy fibers of designated repairs, dual cycles of frozen scopes, and preservation of impossibility witnesses under partial observation."
description: "Ariadne relative repair theory in AAT: scoped repair groupoids, cohomological classification, once-only local generation, dual minimal scopes, and affine realizations."
order: 113
llmsLabel: "AAT Ch. 11: Ariadne Relative Repairs"
sourcePath: "docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md"
---

Once one specifies the operations to hold fixed and the scope of edges permitted to change, one can ask not merely whether a single repair exists, but also determine the totality of all repairs together with the structure of re-identifications (isomorphisms) between them. **Ariadne**, developed in this chapter, is a suite of theorems showing that once local presentations are constructed a single time from primitive operations, the composition and classification of repairs for every permitted change scope can be handled uniformly. Depending on the stage of the argument, we use abelian-group classification, finite-dimensional linear constructions over an arbitrary field, and complete enumeration over finite fields.

The order of quantification in this chapter's logic proceeds from specifying the primitive presentation, actual morphisms, and fixed conditions, through choosing a finite closed cover and constructing local presentations generated once per cover member, to recovering all repairs and all re-identifications for every permitted scope $S$.

## 11.1 Primitive Operations, Projection Kernels, and Fixed Parts

We first define the typed cellular presentation that serves as input to repair problems, lifts of operations in a tower of categories, and the cochain complex measuring their discrepancies.

**Setup 11.1 (Typed presentation and actual operations).**
A finite presentation $K$ consists of cells in four dimensions:

- vertices ($0$-cells),
- named edges ($1$-cells) with source and target,
- faces ($2$-cells) equipped with two parallel paths $\ell_f,r_f$ sharing the same start and end vertices,
- $3$-cells equipped with two typed sequences of face rewrites connecting the same start path and end path.

A path is a finite sequence of edges, where the composition $vw$ traverses path $v$ first and then path $w$. Correspondingly, composition of actual morphisms is written $L_wL_v=L_w\circ L_v$. Further, we give a tower of categories
$\mathcal E\xrightarrow p\mathcal B\xrightarrow q\mathcal D$,
assigning to each vertex $v$ an object $X_v\in\mathcal E$ and to each edge $e:s\to t$ an original edge morphism $L_e^{\mathrm{orig}}:X_s\to X_t$.

A **strongly opcartesian morphism** $l:X\to Y$ with respect to a functor $F$ is a morphism such that for every object $Z$ and every morphism $u:F(Y)\to F(Z)$, precomposition $h\mapsto hl$ is a bijection from the set of morphisms $h:Y\to Z$ satisfying $F(h)=u$ to the set of morphisms $g:X\to Z$ satisfying $F(g)=uF(l)$. We assume that each original edge $L_e^{\mathrm{orig}}$ is strongly opcartesian with respect to $qp$, and that its image $pL_e^{\mathrm{orig}}$ is strongly opcartesian with respect to $q$.

A fiber automorphism with respect to a functor $F$ is an automorphism $a$ satisfying $F(a)=1$. For each edge $e:s\to t$, specify

```math
\kappa_e\in\mathop{\mathrm{Aut}}\nolimits_q(pX_t),\qquad
\widetilde c_e\in\mathop{\mathrm{Aut}}\nolimits_{qp}(X_t),\qquad
p(\widetilde c_e)=\kappa_e,\qquad
\widetilde L_e=\widetilde c_eL_e^{\mathrm{orig}}.
```

Here we call $\kappa_e$ the **core reselection**, $\widetilde c_e$ its **reference lift**, and $\widetilde L_e$ the **reference edge**. Also, for each face $f$, specify $u_f\in\mathop{\mathrm{Aut}}\nolimits_{qp}(X_{t(f)})$ subject to $p(u_f)p(\widetilde L_{\ell_f})=p(\widetilde L_{r_f})$.

At each vertex $v$, define the kernel of projection on fiber automorphisms (hereafter simply called the **projection kernel**) by

```math
A_v=\ker\bigl(\mathop{\mathrm{Aut}}\nolimits_{qp}(X_v)\to
                         \mathop{\mathrm{Aut}}\nolimits_q(pX_v)\bigr).
```

We assume each $A_v$ is an abelian group written additively, and denote its inclusion into $\mathop{\mathrm{Aut}}\nolimits_{qp}(X_v)$ by $\iota_v$.

Then, for each edge $e:s\to t$ and $a\in A_s$, there exists a kernel transport $\rho_e:A_s\to A_t$, uniquely determined by the strong opcartesian property of $\widetilde L_e$, satisfying

**Equation (11.1)**

```math
\iota_t(\rho_e a)\widetilde L_e=\widetilde L_e\iota_s(a).
```

Indeed, since $qp(\widetilde L_e\iota_s(a))=qp(\widetilde L_e)$, factoring via the strong opcartesian property of $\widetilde L_e$ with respect to $qp$ uniquely determines a morphism $\alpha:X_t\to X_t$ with $\alpha\widetilde L_e=\widetilde L_e\iota_s(a)$ and $qp(\alpha)=1$. Constructing the same factorization for the inverse $-a$ shows by uniqueness of factorizations that the two factors compose to the identity on both sides, so $\alpha$ is an automorphism. Projecting by $p$ gives $p(\alpha)p(\widetilde L_e)=p(\widetilde L_e)$, whence $p(\alpha)=1$ by the strong opcartesian property of $p\widetilde L_e$ with respect to $q$. Thus $\alpha$ lies in the projection kernel $A_t$ and determines a unique element $\rho_e a\in A_t$. That $\rho_e$ is a group homomorphism likewise follows from uniqueness of factorizations.

We separately assume that each group homomorphism $\rho_e:A_s\to A_t$ is itself bijective (a group isomorphism)—bijectivity of $\rho_e$ does not follow merely from each $\iota_t(\rho_e a)$ being an automorphism. We also assume that each designated face comparison morphism $u_f$ centralizes the target projection kernel $A_{t(f)}$. Finally, for every $3$-cell, we assume that transporting the designated face comparison morphisms along the actual morphisms of the preceding and succeeding paths and composing along the two rewrite sequences produces two mutually equal comparison morphisms. Here transporting a comparison morphism is defined by the same opcartesian factorization as Equation (11.1). This is an equality imposed between specified actual automorphisms, not an input hypothesis assuming vanishing of the obstruction defined below.

From the data of Setup 11.1, we extract the mismatch of reference edges on each face as an element of the projection kernel and construct a cochain complex up to degree $3$.

**Construction 11.2 (Actual defects and the complex).**
On each face $f$, since $p(u_f\widetilde L_{\ell_f})=p(\widetilde L_{r_f})$, the two path morphisms $u_f\widetilde L_{\ell_f}$ and $\widetilde L_{r_f}$ share the same core. Comparing them via strong opcartesian factorization therefore determines a unique element $\delta_f\in A_{t(f)}$ satisfying

**Equation (11.2)**

```math
u_f\widetilde L_{\ell_f}=\iota_{t(f)}(\delta_f)\widetilde L_{r_f}.
```

We call $\delta_f$ the **defect** of face $f$. Composing Equation (11.1) along the two paths $\ell_f,r_f$ of the face and using Equation (11.2), commutativity of the projection kernel, and centralization by $u_f$ yields agreement of transports $\rho_{\ell_f}=\rho_{r_f}$.

Define the cochain groups $C^0,C^1,C^2,C^3$ to be the direct products of the projection kernels over all vertices, all edge targets, all face targets, and all $3$-cell targets, respectively. Define the path correction $T_w(h)$ and the first two differentials $d^0,d^1$ by

**Equation (11.3)**

```math
T_{\varnothing}(h)=0,\quad T_e(h)=h_e,\quad T_{vw}(h)=\rho_wT_v(h)+T_w(h),\qquad
(d^0b)_e=b_t-\rho_e b_s,\quad
(d^1h)_f=T_{\ell_f}(h)-T_{r_f}(h).
```

Furthermore, for a face rewrite sequence in a $3$-cell, assign $\rho_wc_f$ to a forward step applying face $f$ between a prefix path $v$ and a suffix path $w$, and $-\rho_wc_f$ to a backward step. Write $P_\gamma(c)$ for the sum of these contributions along a rewrite sequence $\gamma$, and define the second differential by
$(d^2c)_g=P_{\gamma_g}(c)-P_{\gamma'_g}(c)$.
Because the transport $\rho$ preserves the face relations $\rho_{\ell_f}=\rho_{r_f}$, the suffix-path transports in this formula are compatible with the intermediate paths along the rewrite.

**Lemma 11.3 (Differentials and modification of operations).**
The differentials and defect of Construction 11.2 satisfy $d^1d^0=0$, $d^2d^1=0$, and $d^2\delta=0$. Moreover, modifying each actual edge morphism to $L_e^h=\iota(h_e)\widetilde L_e$ changes the face defect to $\delta+d^1h$.

**Proof.**
First, induction on path length verifies that for every path $w$,
$T_w(d^0b)=b_{t(w)}-\rho_wb_{s(w)}$
and
$L_w^h=\iota(T_w(h))\widetilde L_w$.
Taking the difference of the former across the two paths $\ell_f,r_f$ yields $0$ because $\rho_{\ell_f}=\rho_{r_f}$, giving $d^1d^0=0$. Substituting the latter into Equation (11.2) and using that $u_f$ centralizes the projection kernel shows that the modified defect is $\delta^h=\delta+T_\ell(h)-T_r(h)=\delta+d^1h$.

Next we prove $d^2d^1=0$. By expanding Equation (11.3), the difference in path corrections produced by a single rewrite step applying face $f$ between prefix $v$ and suffix $w$ is precisely $\rho_w(d^1h)_f$. Summing these differences along a rewrite sequence telescopes all intermediate path contributions, so the difference between two rewrite sequences sharing the same start and end paths is $0$. This is $d^2d^1=0$.

Finally, let $U_{w,f}$ be the face comparison $u_f$ transported along the suffix path $w$. By Equation (11.1) and centralization by $u_f$, $U_{w,f}$ commutes with $\iota(\rho_w a)$: precomposing both composites with $\widetilde L_w$ yields the same morphism, so equality follows from uniqueness of strong opcartesian factorization. Since $\rho_w$ is a composite of edge group isomorphisms, it is surjective, so $U_{w,f}$ commutes with all elements of the target kernel—in particular, with the defects of preceding rewrites. Iteratively substituting Equation (11.2) along the two rewrite sequences of a $3$-cell therefore expresses the difference between the two induced actual comparison morphisms as the projection-kernel element $\iota(P_{\gamma_g}(\delta)-P_{\gamma'_g}(\delta))$. By the equality of actual $3$-cell comparison morphisms in Setup 11.1 and uniqueness of opcartesian factorization, this kernel element is $0$, i.e., $d^2\delta=0$. □

We next introduce substructures and fixed parts of presentations. A subpresentation is called a **closed subpresentation** if it contains all endpoints, all paths, and all rewrites of every cell belonging to it. A **closed cover** is a family of closed subpresentations covering all cells of dimensions $0$ through $3$; finiteness in a **finite closed cover** means that the number of cover members is finite.

A **fixed part** $P=K_{\mathrm{fix}}$ is a closed subpresentation on which the reference edges $\widetilde L_e$ satisfy all Laws including designated comparisons. The restriction map from $K$ to $P$ commutes with all differentials, defects, and modification actions, and $\delta|_P=0$. Set the relative complex to
$C_{\mathrm{fix}}^\bullet=\ker(C^\bullet(K)\to C^\bullet(P))$.
Furthermore, partition the set of edges outside the fixed part $P$ into **always-permitted edges** $E_0$ and named **candidate edges** $\mathsf E$.

## 11.2 Scoped Repairs and Cohomological Classification

When a subset of candidate edges permitted to change (a permitted scope) $S\subseteq\mathsf E$ is specified, the groupoid of actual repairs and re-identifications between them is completely classified by the equations and cohomology of the relative complex $C_S^\bullet$.

**Definition 11.4 (Independent repairs).**
For a permitted scope $S\subseteq\mathsf E$, an **actual repair** is a family of automorphisms $c_e\in\mathop{\mathrm{Aut}}\nolimits_{qp}(X_t)$ satisfying $p(c_e)=\kappa_e$ and actual edge morphisms $L_e=c_eL_e^{\mathrm{orig}}$ satisfying three conditions:

1. $u_fL_{\ell_f}=L_{r_f}$ holds on every face $f$,
2. on the fixed part $P$, they coincide with the specified reference edges,
3. on forbidden candidate edges $e\in\mathsf E\setminus S$, $L_e=\widetilde L_e$.

A morphism between repairs (a re-identification) is a family of automorphisms $b_v\in\mathop{\mathrm{Aut}}\nolimits_{qp}(X_v)$ satisfying $p(b_v)=1$ at every vertex $v$, equal to the identity on vertices of $P$, and satisfying $L'_e=b_tL_eb_s^{-1}$ on every edge $e:s\to t$. We denote this groupoid by $\mathscr R_S(K)$. Both endpoint repairs of a morphism are required to agree with the reference edges $\widetilde L_e$ on forbidden edges.

We define the corresponding scoped relative complex $C_S^\bullet$ by:

**Equation (11.4)**

```math
C_S^1=\{h\in C_{\mathrm{fix}}^1:h_e=0\ (e\in\mathsf E\setminus S)\},\quad
C_S^0=\{b\in C_{\mathrm{fix}}^0:d^0b\in C_S^1\},\quad
C_S^j=C_{\mathrm{fix}}^j\ (j=2,3).
```

**Theorem 11.5 (Ariadne: classification of repairs).**
Under Setup 11.1, for every permitted scope $S\subseteq\mathsf E$, the set of actual repairs and the solution set of $d^1h=-\delta$ ($h\in C_S^1$), as well as the set of actual re-identifications and the set of morphisms $b:h\to h+d^0b$ ($b\in C_S^0$), mutually recover each other. Consequently:

**Equation (11.5)**

```math
\mathscr R_S(K)\ne\varnothing\ \Longleftrightarrow\ [\delta]=0\in H^2(C_S^\bullet),
\qquad
\pi_0\mathscr R_S(K)\text{ is an }H^1(C_S^\bullet)\text{-torsor when nonempty},
\qquad
\mathop{\mathrm{Aut}}\nolimits(h)=H^0(C_S^\bullet)=H^0(C_{\mathrm{fix}}^\bullet).
```

**Proof.**
Given repair data $c_e$, taking $c_e\widetilde c_e^{-1}$ lies in the projection kernel $A_t$ because $p(c_e)=p(\widetilde c_e)=\kappa_e$, determining a unique element $h_e\in A_t$. The inverse correspondence is $c_e=\iota(h_e)\widetilde c_e$. By the strong opcartesian property of the original edges $L_e^{\mathrm{orig}}$, $cL_e^{\mathrm{orig}}=c'L_e^{\mathrm{orig}}$ is equivalent to $c=c'$, so this correspondence is bijective for the actual morphisms $L_e$ themselves. Hence $h_e=0$ is equivalent to matching the reference edge $L_e=\widetilde L_e$.

By Lemma 11.3, the face Laws $u_fL_{\ell_f}=L_{r_f}$ hold on all faces if and only if $d^1h=-\delta$. Applying Equation (11.1) to the re-identification condition $L'_e=b_tL_eb_s^{-1}$ shows that every morphism has precisely the form $h'=h+d^0b$. On forbidden edges $e\in\mathsf E\setminus S$, both endpoint repairs have correction $0$, so $(d^0b)_e=0$ is necessary and sufficient, without requiring the endpoint values $b_v$ themselves to vanish. Thus the complex $C_S^\bullet$ of Equation (11.4) recovers all morphisms without omission.

From this mutual recovery, existence of a repair is equivalent to $\delta$ lying in the image of $d^1$, i.e., $[\delta]=0\in H^2(C_S^\bullet)$. The difference of two solutions lies in $\ker d^1$, and differences connected by isomorphisms coincide with $\mathop{\mathrm{im}}\nolimits d^0$, so $\pi_0\mathscr R_S(K)$ is an $H^1(C_S^\bullet)$-torsor whenever nonempty. The automorphism group is $\ker d^0=H^0(C_S^\bullet)$; since any $b$ with $d^0b=0$ automatically lies in every $C_S^0$, we obtain $H^0(C_S^\bullet)=H^0(C_{\mathrm{fix}}^\bullet)$. Finally, inclusions of permitted scopes $S\subseteq T$ preserve the same coordinates $h,b$ and commute with all correspondences above. □

Changing the reference edges to $\widetilde L^a$ transforms corrections and defects to $h'=h-a$ and $\delta'=\delta+d^1a$, respectively, and transports the conditions on physically fixed edges to $h'_e=-a_e$. Mapping solutions of this affine condition back to the coordinates of Equation (11.4) via $h'+a$ recovers the exact same designated obstruction and entire repair groupoid as the original problem. In particular, when $a$ vanishes on fixed edges, this is an ordinary change of representative within the relative complex.

### Connection to Chapter 8 completions and constrained change families

We verify that the repair groupoid $\mathscr R_S(K)$ constructed here is completely recovered as a concrete instance of the fixed-diagram completions and constrained change families $\mathcal F_{a,H,V}$ introduced in general in Chapter 8.

**Proposition 11.5a (Recovery via all completions and constrained changes).**
The repair groupoid $\mathscr R_S(K)$ of Setup 11.1 is equivalent as a category to both the groupoid of completions with fixed identifications constructed below and the constrained change family $\mathcal F_{a,H_S,V}$ built from primitive group actions. Comparison morphisms retain all components lying in the projection kernels. The evaluation target is the one-point groupoid $E=\mathbf1$ with evaluation condition $V=E$ (imposing no additional evaluation condition), while the fixed-part and forbidden-edge conditions are placed inside the record of the admissibility rule $H_S$.

**Construction and proof.**
First we construct the recovery via diagram completions from Chapter 8. Form the small category $J_K$ generated by the edges of presentation $K$ and invertible designated comparison morphisms $u_f$, subject to the face relations $u_f\ell_f=r_f$. Assign to each vertex the object $X_v$, to each face the designated comparison $u_f$, and impose as conditions the core of each edge, the fixed part $P$, and the values on forbidden edges. Comparison morphisms of completions are required to have components in the projection kernels at all vertices and to preserve the trivialization of the fixed part. By the centralization hypothesis on $u_f$, these comparison morphisms automatically commute with $u_f$. Sending the reconstruction of Theorem 11.5 to each generator produces the objects and all comparison morphisms of the Chapter 8 completion presentation; the inverse reads off the edge morphisms and takes $c_e\widetilde c_e^{-1}$.

The description above strictly fixes the edges of the fixed part $P$ and the fixed identification $\alpha=1$. To display general fixed identifications, it suffices to keep a record that transports the forbidden-edge conditions simultaneously. Specifically, take as objects triples $(L,B,\theta)$ consisting of a repair $L$ as above, a diagram $B$ with the same core, and a natural isomorphism $\theta:L\xrightarrow{\sim}B$ with components in the projection kernels. Transport the designated comparison morphisms along $\theta$, and set the fixed identification to
$\alpha=(\theta|_P)^{-1}:B|_P\to\widetilde L|_P$.
The record on forbidden edges is

```math
B_e=\theta_t\widetilde L_e\theta_s^{-1}\qquad(e\in\mathsf E\setminus S).
```

A comparison morphism is a pair consisting of a repair morphism $\beta:L\to L'$ and a diagram morphism $\gamma:B\to B'$ satisfying $\gamma\theta=\theta'\beta$. Since $\beta|_P=1$ on the fixed part, $\alpha'\gamma|_P=\alpha$ holds. Because $\gamma=\theta'\beta\theta^{-1}$ is uniquely determined and conversely recovers $\beta=\theta'^{-1}\gamma\theta$, all morphisms are preserved. The functor sending a triple to $L$ and the functor $L\mapsto(L,L,1)$ form an equivalence of categories with round-trip natural isomorphism $(1_L,\theta)$. This applies the record-retaining presentation of [Construction 8.8 and Corollary 8.9](../ch08-constrained-changes-and-completions/) to actual diagrams.

It is essential that componentwise conjugation with record transports edge morphisms, fixed identifications, and forbidden-edge conditions simultaneously. For example, for $A=\mathbb F_3$, even if a forbidden edge $e:p\to q$ has the identity as reference, transporting by $\theta_p=1,\theta_q=\tau_1$ yields $B_e=\tau_1$. What is imposed in this presentation is the transported equation $B_e=\theta_q\widetilde L_e\theta_p^{-1}$; changing only the fixed identification while leaving the forbidden condition in the original coordinates would define a different repair problem.

Next, we construct the realization as a constrained change family $\mathcal F_{a,H_S,V}$ from primitive semantic models. At each vertex $v$, place a fixed external group $A_v$ and a varying active sort, declaring all $A_v$-actions, named edges with their $\rho_e$-equivariance, and the face Laws
$\tau_{\delta_f}L_{\ell_f}=L_{r_f}$.
Place no constants on active sorts, allowing empty carriers. The model $a$ keeping the external groups as identities and taking all active sorts to be the empty set is initial in this category. The admissibility rule $H_S$ requires target active carriers to be $A_v$ with the regular action, and fixes operations on $P$ and forbidden edges to the reference maps $x\mapsto\rho_ex$. Comparison morphisms are all equivariant maps preserving the zero element on $P$.

Every equivariant map is a unique translation by $f(x)=f(x+0)=x+f(0)$, each edge map is uniquely classified as $L_e(x)=\rho_ex+h_e$, and the face Laws become precisely the equation $d^1h=-\delta$ of Lemma 11.3 and Theorem 11.5. Since there is a unique change from the initial object $a$ to each target and only a single domain automorphism, the objects and all morphisms of $\mathcal F_{a,H_S,V}$ are precisely $d^1h=-\delta$ and $h'=h+d^0b$. Composing this extraction via evaluation at zero with the reconstruction of Theorem 11.5 yields an equivalence with the repair groupoid $\mathscr R_S(K)$. Note that this is a change problem with a different input from demanding an isomorphism from the original inconsistent presentation to a Law-satisfying target: it specifies an empty source, fixed external groups, and target conditions. Both the forbidden-edge conditions and all comparison morphisms are derived from primitive equivariance equations rather than fed in as a pre-built solution groupoid.

Furthermore, adding to $H_S$ the admissibility record transported by isomorphisms also recovers the general fixed-identification presentation above within this change family. Writing $\theta_v=\tau_{t_v}$, the transported edge coordinates are $h^B=h+d^0t$, the fixed identification is $\alpha=-t|_P$, and the forbidden-edge condition is $h^B_e=(d^0t)_e$. A comparison morphism $b:h\to h'$ maps to $\gamma=t'+b-t$, and $\alpha'+\gamma|_P=\alpha$ is equivalent to $b|_P=0$. Using the record $t$, one recovers $h=h^B-d^0t$ and $b=\gamma-t'+t$, and the forbidden conditions return precisely to $h_e=0$ and $(d^0b)_e=0$. Thus the admissibility records, trivializations, actual repairs, and all comparison morphisms of $\mathcal F_{a,H,V}$ match completely. □

## 11.3 Descent of Projection-Kernel Corrections and Integration Obstructions

When changes on all candidate edges are permitted, gluing repairs across a closed cover is described as a homotopy pullback, and an integration obstruction group $\Omega$ measuring the mismatch between local repairs arises naturally from the long exact sequence.

**Theorem 11.6 (Ariadne: gluing of projection-kernel corrections).**
In this theorem we abbreviate $C^\bullet(X,P_X):=\ker(C^\bullet(X)\to C^\bullet(P_X))$ and $\mathscr R(X):=\mathscr R_{\mathsf E\cap X}(X)$. In particular, for $X=K$, the former is $C_{\mathrm{fix}}^\bullet$ and the latter is $\mathscr R_{\mathsf E}(K)$.
Permit changes on all candidate edges, and take a closed cover $K=U\cup V$ with overlap $W=U\cap V$. Setting $P_X=P\cap X$, the same restriction maps construct a short exact sequence of complexes and an equivalence of repair groupoids with the homotopy pullback:

**Equation (11.6)**

```math
0\to C^\bullet(K,P)\to C^\bullet(U,P_U)\oplus C^\bullet(V,P_V)
 \xrightarrow{r_U-r_V}C^\bullet(W,P_W)\to0,
\qquad
\mathscr R(K)\simeq\mathscr R(U)\times^h_{\mathscr R(W)}\mathscr R(V).
```

When local repairs $h_U,h_V$ exist, their difference $z=h_V|_W-h_U|_W$ is a $1$-cocycle. The two specified local solutions can be joined by a re-identification if and only if $[z]=0\in H^1(W,P_W)$, and a global repair exists (allowing the local solutions to be rechosen) if and only if

**Equation (11.7)**

```math
\omega=[z]=0\quad\text{in}\quad
\Omega=H^1(W,P_W)/(\mathop{\mathrm{im}}\nolimits H^1(U,P_U)+\mathop{\mathrm{im}}\nolimits H^1(V,P_V)).
```

Here the class $\omega$ is independent of the choice of local solutions $h_U,h_V$. Moreover, the connecting homomorphism of the long exact sequence satisfies $\partial[z]=[\delta]$, yielding an isomorphism
$\Omega\cong\ker(H^2(K,P)\to H^2(U,P_U)\oplus H^2(V,P_V))$.

**Proof.**
First we prove the short exact sequence of Equation (11.6). Since each cochain group is a direct product of values on cells, the kernel of the difference map $r_U-r_V$ consists of families agreeing on the overlap and gluing uniquely, which is $C^\bullet(K,P)$. Surjectivity in each degree is obtained by extending values on $W$ by $0$ (zero extension) on the complement in one region, say $U$ (this zero extension itself need not be a cochain map; only the difference and restriction maps are used as cochain maps).

Next we prove equivalence with the homotopy pullback. Given an object of the homotopy pullback with overlap isomorphism $b_W$, zero-extend $b_W$ as a $0$-cochain to one region and shift that region's local solution by $d^0b$; the corrections then match strictly on shared edges and glue edge by edge to a global repair. Since the commutativity condition for morphisms is precisely agreement of values at shared vertices, unique gluing establishes full faithfulness of the functor. For a general finite closed cover, imposing the cocycle condition $b_{ij}+b_{jk}=b_{ik}$ on triple intersections allows strictification similarly by choosing one cover member containing each vertex to construct local $0$-cochains.

Next we analyze the integration obstruction $\omega$. The difference $z=h_V|_W-h_U|_W$ of two local solutions is a $1$-cocycle because $d^1z=(-\delta|_W)-(-\delta|_W)=0$. Existence of a re-identification joining the two specified local solutions is equivalent to $z=d^0b_W$, i.e., $[z]=0\in H^1(W,P_W)$. Changing the local solutions $h_U,h_V$ to other local solutions shifts $z$ by the difference of restrictions of $1$-cocycles from the two regions, so the class $\omega=[z]$ in the quotient group $\Omega$ of Equation (11.7) does not depend on the choice of local solutions. If $\omega=0$, we can rechoose the local solutions so that their difference has the form $d^0b_W$, and the gluing above produces a global solution. Conversely, if a global solution exists, taking its restrictions as the local solutions makes $z=0$.

Finally, we compute the connecting homomorphism $\partial$. Lifting $z=h_V|_W-h_U|_W$ along $r_U-r_V$ to $(-h_U,-h_V)$, its differential is $(-d^1h_U,-d^1h_V)=(\delta_U,\delta_V)$, which matches the restrictions of the global defect $\delta$; hence $\partial[z]=[\delta]$, including sign. Reading off the kernel and image of the connecting homomorphism in the long exact sequence via this lift yields the isomorphism between the quotient group $\Omega$ and $\ker(H^2(K,P)\to H^2(U,P_U)\oplus H^2(V,P_V))$. □

## 11.4 Once-Only Local Generation Across All Scopes and Strict Assembly

When the projection kernels are finite-dimensional vector spaces over an arbitrary field $k$ and transports are linear, constructing local presentations $\mathcal I_i$ once per cover member by eliminating unshared always-permitted variables allows completely recovering all repairs and re-identifications for any permitted scope $S$ via strict assembly.

**Theorem 11.7 (Ariadne: once-only generation over an arbitrary field and complete recovery).**
Let $k$ be an arbitrary field. Assume each projection kernel $A_v$ is a finite-dimensional $k$-vector space and each transport $\rho_e$ is linear; give bases of the kernels, the inclusions $\iota_v$ of projection kernels into fiber automorphism groups, and the coordinates of transports and defects extracted from primitive operations. Take a finite closed cover $(U_i)$. From this input, one can construct local presentations $\mathcal I_i$ shared across all permitted scopes $S\subseteq\mathsf E$, together with mutually inverse functors

**Equation (11.8)**

```math
\mathscr R_S(K)\ \underset{\mathrm{rec}_{\mathcal U,S}}{\overset{\mathrm{coord}_{\mathcal U,S}}{\rightleftarrows}}
\mathrm{Glue}_S(\mathcal I_i).
```

This correspondence preserves candidate edge names and values, actual edge morphisms, all re-identifications, and inclusions of permitted scopes. Moreover, comparison functors associated with cover refinements, changes of assembly order or parenthesization, and changes of bases, sections, or references all commute with reconstruction into the same actual operations.

**Construction and proof.**
We proceed in five stages.

**Stage 1: Construction of local presentations $\mathcal I_i$.**
For each cover member $U_i$, set its overlap with the others to $W_i=\bigcup_{j\ne i}(U_i\cap U_j)$. Decompose the relative edge space as a direct sum
$C_i^1=X_i\oplus Z_i$,
where $X_i$ is the correction space of unshared always-permitted edges not contained in $W_i$, and $Z_i$ retains the corrections of all candidate edges in $U_i$ and all shared always-permitted edges. Setting $V_i=C^2(U_i,P_i)$, $B_i=C^0(U_i,P_i)$, and $r_i=-\delta_i$, write the local differentials in components as

```math
d_i^1(x,z)=D_ix+F_iz,\qquad d_i^0b=(a_ib,c_ib),\qquad D_ia_i+F_ic_i=0.
```

Choose a basis of $\mathop{\mathrm{im}}\nolimits D_i$ from linearly independent columns of the matrix $D_i$, and construct a linear section
$s_i:\mathop{\mathrm{im}}\nolimits D_i\to X_i$
sending each basis column to its preimage (so $D_is_i=1$). Denote the quotient map by $\pi_i:V_i\to\mathop{\mathrm{coker}}\nolimits D_i$ and the internal kernel by $N_i=\ker D_i$, and define

**Equation (11.9)**

```math
R_i=\{z:\pi_iF_iz=\pi_ir_i\},\qquad \mathop{\mathrm{Ob}}\nolimits\mathcal I_i=R_i\times N_i,
\qquad
\mathrm{rec}_i(z,k)=(s_i(r_i-F_iz)+k,z),
\qquad
\mathrm{coord}_i(x,z)=(z,x-s_i(r_i-F_iz)).
```

The public relation $R_i$ may be empty. The relation $\pi_iF_iz=\pi_ir_i$ guarantees $r_i-F_iz\in\mathop{\mathrm{im}}\nolimits D_i$, allowing application of the section $s_i$; and for any solution $(x,z)$ of $D_ix+F_iz=r_i$, the difference $x-s_i(r_i-F_iz)$ in the second formula lies in $N_i=\ker D_i$. Substituting one into the other verifies that both compositions of $\mathrm{rec}_i$ and $\mathrm{coord}_i$ are the identity.

For morphisms, keep all original vertex corrections $b\in B_i$ intact and define their action on objects by

**Equation (11.10)**

```math
b:(z,k)\longmapsto(z+c_ib,k+\gamma_ib),\qquad
\gamma_ib=a_ib-s_iD_ia_ib\in N_i.
```

By the relation $F_ic_i=-D_ia_i$, we have
$\mathrm{rec}_i(b\cdot(z,k))=\mathrm{rec}_i(z,k)+d_i^0b$.
Addition and negation give composition and inverses, defining an action groupoid that retains all distinct $b$ connecting the same two objects.

**Stage 2: Strict assembly and recovery of global repairs.**
For each permitted scope $S\subseteq\mathsf E$, take the full subgroupoid obtained by imposing $z_e=0$ on forbidden candidate edges $e\in\mathsf E\setminus S$; the condition on morphisms is then precisely $(c_ib)_e=0$. The objects of the strict assembly $\mathrm{Glue}_S(\mathcal I_i)$ are families of local objects whose coordinates $z_i$ agree strictly on all shared edges, and its morphisms are families of local morphisms whose corrections $b_i$ agree strictly on all shared vertices.

Because shared edges are retained in $Z_i$ without elimination, the local corrections $h_i=\mathrm{rec}_i(z_i,k_i)$ reconstructed by Equation (11.9) agree strictly on shared edges. Hence defining $h_e=(h_i)_e$ and $b_v=(b_i)_v$ from any cover member containing each edge or vertex uniquely glues global corrections and re-identifications. Since every face and $3$-cell lies with all its references in some cover member, the global repair equations hold. The inverse functor restricts global repairs and re-identifications to each cover member and applies Equation (11.9) to coordinatize them; the two functors are mutually inverse on both objects and morphisms. Finally, returning to actual operations via $L_e=\iota(h_e)\widetilde L_e$ completely recovers the repair groupoid $\mathscr R_S(K)$ by Theorem 11.5.

From this construction, a repair exists if and only if $z_i\in R_i$ for each $i$, shared values match, and forbidden candidate edges vanish: sufficiency follows by setting $k_i=0$, and varying internal kernel elements $k_i\in N_i$ produces all solutions sharing the same public values $z_i$. Moreover, when $R_i$ is nonempty, choosing a basis of the row space of $\pi_iF_i$ and confirming compatibility of the right-hand side from nonemptiness expresses $R_i$ by at most $\dim Z_i$ linearly independent affine equations; when $R_i$ is empty, it is represented by the inconsistent equation $0=1$.

**Stage 3: Comparisons under changes of choices.**
The comparison functor changing a section $s_i\to s_i'$ is given by
$(z,k)\mapsto(z,k+(s_i-s_i')(r_i-F_iz))$ and $b\mapsto b$.
Changing bases transports coordinates of the same kernel elements, and changing reference edges transports $h\mapsto h-a$ along with fixed conditions. Because each has the form $\mathrm{coord}'\circ\mathrm{rec}$, it commutes with reconstruction into actual operations. Changing the cover is given by the same formula—reconstructing cell values, restricting to the new cover, and coordinatizing. Composition of comparisons among three presentations necessarily agrees because the intermediate $\mathrm{rec}\circ\mathrm{coord}=1$.

**Stage 4: Assembly of intermediate regions and commutativity of order and refinement.**
To group an intermediate region $U_A=\bigcup_{i\in A}U_i$ for a subset of indices $A$, keep in $Z_A$ all candidate edges in $U_A$ and all always-permitted edges shared with the exterior $\bigcup_{j\notin A}U_j$, and place the remaining always-permitted edges into $X_A$ (including always-permitted edges previously shared among child regions that have now become internal to $U_A$). Construct $D_A,F_A,r_A$ from all vertex corrections $B_A$ and all local faces in $U_A$, choose a section $s_A$ from a basis of the image, and define $\mathcal I_A$ verbatim by Equations (11.9)–(11.10).

The functor from strict assembly of the child regions to $\mathcal I_A$ first reconstructs actual cell values via each $\mathrm{rec}_i$, glues $h_A$ and all vertex labels $b_A$ by agreement on shared values, and then applies $\mathrm{coord}_A$. The inverse functor reconstructs cell values via $\mathrm{rec}_A$, restricts to each child region, and applies $\mathrm{coord}_i$. Both compositions are the identity on objects and morphisms. In particular, the new internal coordinate
$k_A=x_A-s_A(r_A-F_Az_A)\in\ker D_A$
is retained without losing pre-elimination values, and the internal action of morphisms remains $a_Ab_A-s_AD_Aa_Ab_A$, preserving automorphisms. Because all candidate edge values remain in $Z_A$, this correspondence preserves the forbidden-zero conditions for every permitted scope $S$.

Applying this operation at every internal node of a hierarchical assembly tree yields mutually inverse functors between the presentation for any parenthesization and assembly order and global cell values. Comparison between two presentations reconstructs from one and coordinatizes in the other, so compositions of three comparisons agree by the intermediate $\mathrm{rec}\circ\mathrm{coord}=1$. Cover refinement uses restriction of the same actual cell values and therefore commutes with this comparison, so all comparison diagrams mixing order exchanges, re-parenthesizations, refinements, and intermediate eliminations commute.

**Stage 5: Effective computation and enumeration over finite fields.**
Assume that bases of the finite-dimensional kernel spaces are given and that arithmetic and zero testing in $k$ are effective. Then Gaussian elimination terminates in finitely many elementary row operations and computes images, kernels, sections, and all formulas above in finitely many steps (the existence construction over an arbitrary field does not itself require this effectivity). Furthermore, when $k$ is a finite field, enumeration of all corrections and all vertex re-identifications is also finite, and the enumeration obtained by direct evaluation of the primitive equations agrees completely with that produced by Equation (11.9) by mutual invertibility. □

## 11.5 Feasibility, Impossibility Witnesses, and Minimal Scopes

Using the quotient space (cokernel) obtained by eliminating all always-permitted edges from the locally generated relations, repairability for any permitted scope $S$, dual witnesses of impossibility, and inclusion-minimal repairable scopes are completely characterized as transversals of a hypergraph.

**Theorem 11.8 (Ariadne: dual classification of all permitted scopes).**
Over a field $k$, assume each projection kernel $A_v$ is a finite-dimensional $k$-vector space and each kernel transport $\rho_e$ is a $k$-linear isomorphism. Write the global primitive differential of Theorem 11.7 split into always-permitted edges and candidate edges as
$Dx+\sum_{e\in\mathsf E}E_ey_e=-\delta$,
where $D$ includes all always-permitted edges. Construct the quotient space and maps

```math
\pi_{\mathrm{ob}}:C_{\mathrm{fix}}^2\to\mathsf O=\mathop{\mathrm{coker}}\nolimits D,\quad
o=\pi_{\mathrm{ob}}(-\delta),\quad B_e=\pi_{\mathrm{ob}}E_e,\quad
\mathsf R_S=\sum_{e\in S}\mathop{\mathrm{im}}\nolimits B_e.
```

Then for every permitted scope $S\subseteq\mathsf E$,
$\mathscr R_S(K)\ne\varnothing\iff o\in\mathsf R_S$.
Furthermore, for each element $\lambda\in\mathsf O^*$ of the dual space, set
$E_\lambda=\{e\in\mathsf E:\lambda B_e\ne0\}$,
and define the support family of impossibility witnesses by
$\mathcal H_o=\{E_\lambda:\lambda(o)\ne0\}$.
Then the repairable scopes $S$ coincide precisely with the transversals of $\mathcal H_o$ (subsets intersecting every $E_\lambda\in\mathcal H_o$), and the inclusion-minimal repairable scopes coincide with the minimal transversals of $\mathcal H_o$.

**Proof.**
Applying the quotient map $\pi_{\mathrm{ob}}$ to the global repair equation $Dx+\sum_{e\in S}E_ey_e=-\delta$ gives $\sum_{e\in S}B_ey_e=o$, so $o\in\mathsf R_S$ is necessary. Conversely, if candidate corrections $(y_e)_{e\in S}$ satisfy the quotient equation, then $-\delta-\sum_{e\in S}E_ey_e\in\mathop{\mathrm{im}}\nolimits D$, so using a section $s$ of $D$ and setting
$x=s\bigl(-\delta-\sum_{e\in S}E_ey_e\bigr)+k$ ($k\in\ker D$)
recovers all global solutions. This coincides with the equation obtained by strictly assembling the local relations and successively eliminating internal variables and shared always-permitted variables: both projections express the same existential quantification of the global equation, and Theorem 11.7 recovers all of its solutions.

Next we prove the equivalence with transversals. If $o\in\mathsf R_S$, then for any $\lambda\in\mathsf O^*$ with $\lambda(o)\ne0$, there must exist some $e\in S$ with $\lambda B_e\ne0$, so $S\cap E_\lambda\ne\varnothing$. Conversely, if $o\notin\mathsf R_S$, extend a basis of $\mathsf R_S$ together with $o$ to a basis of $\mathsf O$, and form a linear functional $\lambda\in\mathsf O^*$ vanishing on $\mathsf R_S$ and taking value $1$ on $o$. This $\lambda$ satisfies $\lambda(o)=1\ne0$ and $S\cap E_\lambda=\varnothing$, so $S$ is not a transversal of $\mathcal H_o$. Thus repairable scopes coincide with transversals, and since the inclusion order is the same, minimal elements also coincide.

As special cases, if $o=0$, the witness family $\mathcal H_o$ is empty and the unique minimal scope is $\varnothing$. If repair is impossible even when all candidate edges are permitted, applying the separation above to $S=\mathsf E$ yields $\varnothing\in\mathcal H_o$, so no transversal exists.

Note also that the same quotient map induces an isomorphism
$\mathsf O/\mathsf R_{\mathsf E}\cong C_{\mathrm{fix}}^2/\mathop{\mathrm{im}}\nolimits d^1$,
and the kernel of the induced differential $\bar d^2$ on this quotient space is $H^2(C_{\mathrm{fix}}^\bullet)$. The image of the requirement class $o$ is $[-\delta]$, which lies in this kernel by Lemma 11.3 ($d^2\delta=0$). Since $\mathsf E$ is finite, all permitted scopes can be enumerated, and when the base field is finite, all dual witness vectors and all solutions can also be completely enumerated. All re-identifications on repairable scopes are recovered by Equation (11.4). □

## 11.6 Presentation Comparison, Internal Replacement, and Contextual Equivalence

We formulate conditions under which replacing the internal structure of a subregion by another presentation preserves the entire repair groupoid (or repair existence) when composed with any external environment.

First, specify the data used for scoped strict assembly: a set of candidate names $\mathsf E$, sets of correction values $V_e$ with a zero element ($e\in\mathsf E$), groupoids $\mathcal I,\mathcal I'$, and maps $z_e:\mathop{\mathrm{Ob}}\nolimits\mathcal I\to V_e$ reading off candidate values of objects. For each permitted scope $S\subseteq\mathsf E$, let $\mathcal I_S$ be the full subgroupoid of objects with $z_e=0$ on forbidden candidate edges $e\notin S$. Specify functors $\beta:\mathcal I\to\mathcal B$ and $\beta':\mathcal I'\to\mathcal B$ reading off shared values and shared vertex morphisms, and an external region functor $\gamma:\mathcal J\to\mathcal B$. The strict pullback consists of pairs of objects $(x,y)$ with $\beta x=\gamma y$ and pairs of morphisms $(f,g)$ with $\beta f=\gamma g$. External permission conditions are likewise imposed as full subgroupoids $\mathcal J_T$. In Theorem 11.7, the functors reading off shared edge values and shared vertex corrections provide precisely these data.

**Theorem 11.9 (Ariadne: replacements compatible with the exterior).**
When all projection-kernel corrections are permitted, an equivalence of categories $F:\mathcal I\simeq\mathcal I'$ compatible with the functors to the shared groupoid $\mathcal B$ ($\beta'F\cong\beta$) induces an equivalence of homotopy pullbacks
$\mathcal I\times^h_{\mathcal B}\mathcal J\simeq\mathcal I'\times^h_{\mathcal B}\mathcal J$
for every external region $\mathcal J\to\mathcal B$.

In the case of scoped strict assembly, assume mutually quasi-inverse functors $F,G$ preserve candidate values, satisfy $\beta'F=\beta$ and $\beta G=\beta'$ strictly, and have unit and counit whose images in the shared groupoid $\mathcal B$ are identity morphisms. Then for all permitted scopes $S,T$,
$\mathcal I_S\times_{\mathcal B}\mathcal J_T\simeq\mathcal I'_S\times_{\mathcal B}\mathcal J_T$.

**Proof and generation of primitive comparisons.**
For homotopy pullbacks, define a functor sending an object $(x,y,\theta:\beta x\cong\gamma y)$ to $(Fx,y,\theta\circ(\beta'Fx\cong\beta x))$ and a morphism $(f,g)$ to $(Ff,g)$. Substituting the quasi-inverse, unit, and counit into the same formula yields a two-sided quasi-inverse.

For strict assembly, $\beta'F=\beta$ preserves strict equality on objects and morphisms, and preservation of candidate values restricts $F,G$ to the full subgroupoids $\mathcal I_S,\mathcal I'_S$. Pairing the unit and counit with identity morphisms on the exterior gives morphisms in the strict pullback because their images in $\mathcal B$ are identities, providing two-sided natural isomorphisms for $(F,1)$ and $(G,1)$.

Concrete families directly constructing these conditions from primitive inputs include presentation isomorphisms that are the identity on the shared part and candidate names, and actual object isomorphisms $j_v$ at each vertex transporting the category tower, original edges, reference edges, and designated comparison morphisms commutatively. Indeed, conjugation $a\mapsto j_vaj_v^{-1}$ gives an isomorphism of projection kernels, preserves kernel transports $\rho_e$ by uniqueness in Equation (11.1), preserves defects by Equation (11.2), and preserves repairs and re-identifications by composition of actual morphisms. The inverse is conjugation by $j_v^{-1}$ and preserves all forbidden-zero conditions. In the linear case, transport this to the locally generated presentation via $\mathrm{coord}'\circ\mathrm{rec}$. Moreover, internal edge subdivision in Section 11.8 provides a concrete family of comparisons that are not presentation isomorphisms. Since being the identity on the shared part is closed under composition, all such comparisons remain compatible with arbitrary external environments. □

If one focuses not on equivalence of the entire repair groupoid, but solely on agreement of **repair existence** after composing with any external environment, then in affine families over an arbitrary field this is completely equivalent to agreement of the projected relation sets on the shared part.

**Proposition 11.10 (Contextual equivalence in affine families over an arbitrary field).**
Let two regions $U,U'$ using the affine operations of Section 11.9 share a common presentation $W$, reference operations, cores, designated comparison morphisms, fixed part, and shared candidate names $\mathsf E_W$ (internal candidate names may differ). For each shared permitted scope $S\subseteq\mathsf E_W$, specify internal permitted scopes $a_U(S),a_{U'}(S)$, and let $C_U(S),C_{U'}(S)$ be the sets of shared repair values obtained by setting forbidden candidates to zero and eliminating internal variables. Assume that the family of external environments $\mathcal V_S$ uses the same shared permitted scope $S$ and contains the one-point environment $\mathrm{Pin}_S(t)$ constructed below for every permitted shared repair value $t$.

Then, for each $S$, agreement of shared relations $C_U(S)=C_{U'}(S)$ is equivalent to agreement of repair existence after composition with every external environment $V\in\mathcal V_S$. Consequently, the two conditions universally quantified over all $S$ are also equivalent.

**Proof.**
Since repair existence after composing with an external environment $V$ is equivalent to $C_U(S)\cap C_V(S_V)\ne\varnothing$, the forward implication from $C_U(S)=C_{U'}(S)$ is immediate.

For the converse, suppose there exists a distinguishing point $t\in C_U(S)\setminus C_{U'}(S)$. Construct the one-point environment $\mathrm{Pin}_S(t)$ from the shared presentation $W$ as follows. For each shared edge $e$ outside the fixed part, adjoin a parallel new candidate edge $f_e$ with reference edge $\widetilde L_{f_e}=\tau_{t_e}\widetilde L_e$, the same linear core as $e$, and a new face $e=f_e$ with the identity as designated comparison morphism. Forbid all new candidate edges $f_e$. Take $L_e^{\mathrm{orig}}$ as the original edge and $\tau_{t_e}\widetilde c_e$ as the reference lift of the core reselection; since the translation $\tau_{t_e}$ lies in the projection kernel, $p(\tau_{t_e}\widetilde c_e)=\kappa_e$, preserving the specified core reselection. Keep all existing faces and $3$-cells of $W$ and add no new $3$-cells.

Because $t$ is a shared repair, it satisfies the existing Laws of $W$, and the cores on the new faces match. Since corrections on the new candidate edges vanish by prohibition, the actual equations on the new faces are
$\tau_{h_e}\widetilde L_e=\tau_{t_e}\widetilde L_e$,
i.e., $h_e=t_e$. Fixed edges are already fixed to $t_e=0$. Hence the shared relation of this one-point environment $\mathrm{Pin}_S(t)$ is the singleton $\{t\}$, and by hypothesis it belongs to the admissible environment family $\mathcal V_S$. Composing with it yields a repair with $U$ but none with $U'$, contradicting agreement of existence. The opposite difference $C_{U'}(S)\setminus C_U(S)$ is handled identically.

Note that the hypothesis of containing one-point environments cannot be deduced merely from "closure under adding parallel edges": for example, for the empty family of environments, agreement of existence holds vacuously. □

As a concrete example, comparing the relations $z=y$ and $z=2y$ over $\mathbb F_3$, when the internal candidate $y$ is forbidden both shared relations are $\{0\}$, and when $y$ is permitted both are the entire space. Thus contextual equivalence for repair existence does not require agreement of internal values. Moreover, adding free internal variables or automorphisms changes the full repair groupoid while keeping the same shared relation; comparing all repairs together with their re-identifications requires the morphism- and reconstruction-preserving comparisons of Theorem 11.9.

## 11.7 Symbolic Generation and Value Updates

When the linear structure matrices (kernel transports) are fixed while only the defects depend affinely on unknown parameters $v$, the entire skeleton of the local presentations can be generated symbolically before observing or acquiring concrete values of $v$.

**Theorem 11.11 (Ariadne: generation prior to acquiring values).**
Fix a presentation, kernel transports, and bases, and consider an affine family generating local equations
$D_ix_i+F_iz_i=r_{i,0}+B_i^{\mathrm{par}}v$
from primitive operation parameters $v\in\mathsf V\subseteq k^m$, where $\mathsf V$ is the solution set (possibly empty) of an affine system in the ambient coordinates $k^m$ (the coefficient matrix $B_i^{\mathrm{par}}$ is distinct from the vertex correction space $B_i$). Assume every parameter $v\in\mathsf V$ gives actual operations satisfying the $3$-cell coherence conditions. Then the public relations, internal kernels, sections, re-identification actions, and reconstruction formulas can be constructed before acquiring concrete values of $v$. Subsequent defect-only value updates commute with existence testing, all solutions, and reconstruction into actual operations for every permitted scope $S$.

**Proof and concrete input family.**
Replace the right-hand side $r_i$ in Equation (11.9) with the symbolic affine expression $r_{i,0}+B_i^{\mathrm{par}}v$. Then the quotient map $\pi_i$, matrices $D_i,F_i$, internal kernel $N_i$, section $s_i$, and internal action $\gamma_i$ of re-identifications are all independent of $v$. Only the right-hand side $\pi_i(r_{i,0}+B_i^{\mathrm{par}}v)$ of the public relation and the affine term of $\mathrm{rec}_i$ change. Because the two mutually inverse identities between $\mathrm{rec}_i$ and $\mathrm{coord}_i$ hold formally with $v$ as indeterminates, they continue to hold after substituting any value $v\in\mathsf V$. The forbidden-zero conditions on candidate edges and matching conditions on shared edges are also identical before and after substitution.

In a concrete affine operation family, take each reference edge to be $x\mapsto M_ex+t_e(v)$ and each designated face comparison to be a translation $\tau_{c_f(v)}$, with $M_e$ known invertible matrices and $t_e(v),c_f(v)$ affine expressions in $v$. Because translation components compose along paths as $t_{vw}=M_wt_v+t_w$, face defects are affine expressions in $v$. Face core equalities are $M_{\ell_f}=M_{r_f}$, and $3$-cell equalities of actual comparison morphisms are equalities of transported sums of the specified $c_f(v)$. Hence all these coherence conditions are affine equations in the ambient space $k^m$. Adjoining the Laws for reference edges on the fixed part in the same way defines $\mathsf V$ as their common zero locus.

When $\mathsf V$ is nonempty, one may choose a basepoint as origin and rewrite in independent linear parameters, but the construction above uses the ambient coordinates $k^m$ directly and therefore requires neither choosing an origin nor assuming $\mathsf V$ is nonempty. To test validity over a specific subspace, one simply checks the constant term and free-parameter coefficients after substitution. For each $v\in\mathsf V$, since $M_e$ is invertible and arbitrary translations are realizable, actual operations exist for every parameter; in particular, in families with no $3$-cells or with identity designated comparisons, coherence is verified directly. Note that updating the linear components $M_e$ themselves requires regenerating the matrices $D_i,F_i$. □

Specifying unknown parameters $v$, known structure matrices, and acquired linear information turns these symbolic equations directly into the input for the observation problems of Chapter 21, which analyze the information needed for existence testing versus choosing a concrete numerical repair while preserving the distinction between their outputs.

## 11.8 Internal Edge Subdivision

Decomposing an always-permitted edge outside the shared part into two edges passing through a new internal vertex leaves the repair groupoids for all permitted scopes, cohomological obstructions, and holonomies of old loops invariant, provided the new vertex is not fixed.

**Theorem 11.12 (Ariadne: invariance under subdivision).**
For an always-permitted edge $e:s\to t$ outside the shared part $W$, give a factorization of actual morphisms $\widetilde L_e=L_2L_1$ ($s\xrightarrow{e_1}w\xrightarrow{e_2}t$). Assume both factors $L_1,L_2$ have the strong opcartesian property and isomorphic kernel transports of Setup 11.1 (so the projection kernel $A_w$ at the new vertex $w$ is also abelian via the isomorphism $\rho_1:A_s\cong A_w$). Include $w$ in neither the fixed part nor the shared part, make both $e_1,e_2$ always-permitted edges, and keep candidate names unchanged. Let $K'$ be the presentation obtained by replacing every occurrence of $e$ in all paths, faces, and $3$-cells with $e_1e_2$. Then for every permitted scope $S\subseteq\mathsf E$, there is an equivalence of categories
$\mathscr R_S(K')\simeq\mathscr R_S(K)$
preserving shared objects and shared morphisms, scope inclusions, strict assembly with the exterior, relative cohomology, designated obstructions, and holonomies of old loops.

**Construction and proof.**
Composition of the commutative squares for transport and uniqueness of factorization give $\rho_e=\rho_2\rho_1$, and the actual composite of the two corrected edges is

```math
\iota_t(h_2)L_2\iota_w(h_1)L_1
 =\iota_t(h_2+\rho_2h_1)\widetilde L_e.
```

Define the contraction functor $F:\mathscr R_S(K')\to\mathscr R_S(K)$ by setting $h_e=h_2+\rho_2h_1$ on edge $e$ and restricting morphisms to old vertices. Define the inverse functor $G:\mathscr R_S(K)\to\mathscr R_S(K')$ by setting $h_1=0,h_2=h_e$ and $b_w=\rho_1b_s$ at the new vertex. Since actual composites of all substituted paths match, $F,G$ preserve Laws and morphisms, and $FG=1$ strictly.

A natural isomorphism $GF\Rightarrow 1$ is given by the re-identification that is $0$ at old vertices and $h_1$ at the new vertex $w$. This re-identification applies corrections $(h_1,-\rho_2h_1)$ to the two edges $e_1,e_2$, sending $(0,h_2+\rho_2h_1)$ precisely to $(h_1,h_2)$. Naturality follows from the condition $k_1-h_1=b'_w-\rho_1b_s$ satisfied by a morphism $b'$ of $K'$ on $e_1$: indeed, lifting a morphism $b$ of the old presentation $K$ between specified subdivided objects uniquely determines the new-vertex component $b'_w=k_1-h_1+\rho_1b_s$, recovering all morphisms (every $\mathrm{Hom}$ set).

At the level of complexes, the change of coordinates
$b'\mapsto(b'|_K,b'_w-\rho_1b'_s)$, $h'\mapsto(Fh',h_1)$
splits the relative complex as a direct sum

```math
C_S^\bullet(K')\cong C_S^\bullet(K)\oplus[A_w\xrightarrow{1}A_w]_{0,1},
\qquad d'^1(h,a)=d^1h,\quad d'^2=d^2,\quad\delta'=\delta.
```

Because the added complex $[A_w\xrightarrow{1}A_w]_{0,1}$ is contractible via the identity as chain homotopy, all cohomology groups and designated obstruction classes are preserved. Moreover, all subdivided repairs lying over a single repair are given by $h_1=a,h_2=h_e-\rho_2a$ for arbitrary $a\in A_w$, connected by unique new-vertex re-identifications. Thus there is an isomorphism of groupoids
$\mathscr R_S(K')\cong\mathscr R_S(K)\times\mathop{\mathrm{Pair}}\nolimits(A_w)$,
where $\mathop{\mathrm{Pair}}\nolimits(A_w)$ is the contractible groupoid with object set $A_w$ and a unique morphism between any two objects.

In the linear generation of Theorem 11.7, the column matrix for always-permitted edges satisfies $D'=DF_{E_0}$ with $F_{E_0}$ surjective, so $\mathop{\mathrm{im}}\nolimits D'=\mathop{\mathrm{im}}\nolimits D$. Hence in the same face coordinates, the cokernel $\mathsf O$, requirement class $o$, candidate maps $B_e$, witness family $\mathcal H_o$, and minimal scopes all coincide. Because the subdivided edge is unshared, the public relations $R_i$ are also invariant, and complete recovery simply adds the free parameter $a\in A_w$ above. Since $F,G$ and the natural isomorphism are all the identity on the shared part, they extend by the identity to external regions and are compatible with strict assembly.

Finally, the holonomy of an old loop means the actual composite $L_\gamma:X_v\to X_v$ of a path $\gamma$ starting and ending at an old vertex $v$. Under re-identification, it transforms by conjugation $L_\gamma\mapsto b_vL_\gamma b_v^{-1}$. Because actual composites of old paths match before and after substitution, holonomy is completely preserved, including identification at the basepoint $v$. □

## 11.9 Realization in Affine Operations and Examples

We instantiate the abstract framework of this chapter in the tower of invertible affine maps over an arbitrary field and prove that all inputs and reconstructions of the theorems are obtained solely from evaluation and composition of primitive maps. Five concrete examples then numerically verify the behavior of each theorem and the role of its hypotheses.

**Theorem 11.13 (Ariadne: complete construction for affine operations).**
For any field $k$ and finite-dimensional $k$-vector space $A$, form the tower of categories of all invertible affine maps
$B\mathop{\mathrm{Aff}}\nolimits_k(A)\to B\mathop{\mathrm{GL}}\nolimits_k(A)\to\mathbf1$.
Specify original edges and reference edges as invertible affine maps and designated face comparison morphisms as translations, assuming that linear components match on faces, actual comparison morphisms cohere on $3$-cells, and reference edges satisfy all Laws including designated comparisons on the fixed closed subpresentation. Then all hypotheses of Setup 11.1 and relative repair are satisfied, and all inputs and reconstructions of Theorems 11.5–11.12 can be generated solely from evaluation and composition of primitive maps.

**Proof.**
Writing an affine map as $(M,t):x\mapsto Mx+t$, composition is $(N,u)(M,t)=(NM,Nt+u)$ and the inverse is $(M^{-1},-M^{-1}t)$. The projection kernel of this tower consists precisely of maps $\tau_a=(1,a)$ with identity linear part, i.e., the abelian group $A$. Since all morphisms are invertible, opcartesian factorizations are obtained uniquely as $gl^{-1}$. The conjugation relation $(M,t)\tau_a=\tau_{Ma}(M,t)$ gives kernel transport $\rho_e=M_e$, which is a linear isomorphism. An affine map $(M,t)$ centralizing all translations satisfies $Ma=a$ for all $a\in A$, hence $M=1$, so designated face comparisons are precisely translations.

The ratio $\widetilde c=\widetilde L(L^{\mathrm{orig}})^{-1}$ of reference and original edges provides the reference lift of the core reselection. When linear components of the two paths of each face match, the defect and corrected operations are given by

**Equation (11.11)**

```math
\delta_f=c_f+t_{\ell_f}-t_{r_f},\qquad
L_e^h(x)=M_ex+t_e+h_e.
```

Actual path composition yields the differential formulas of Equation (11.3), and translation comparison equalities on $3$-cells give the coherence condition of Lemma 11.3. Re-identifications consist of all translations in the projection kernel, so all morphisms are completely recovered.

Choosing a basis $(e_j)$ of $A$, evaluating a primitive map $L$ yields all coordinates via $t=L(0)$ and $Me_j=L(e_j)-L(0)$. Differential matrices are obtained by evaluating basis vectors at each vertex, edge, and face in Equation (11.3) and rewrite sequences. Because this method retains every coordinate of the projection kernels directly, no internal kernels or automorphisms are lost. Feeding the data thus generated from primitive operations into the image/kernel/section construction of Theorem 11.7 and returning via Equation (11.11) recovers the concrete affine operations themselves. When $k$ is a finite field, this entire procedure executes solely by evaluating and composing finite tables of maps. □

All five examples below are constructed using this tower of affine operations as primitive input.

**Example 11.14 (A coherent finite transformation network).**
Take $A=\mathbb F_3$, a single fixed vertex $p$, and six loop edges $e,a,b,c,r_x,r_y$. The fixed part consists of vertex $p$ and two edges $r_x,r_y$, whose operations are defined using parameters $(x,y)\in\mathbb F_3^2$ by $r_x(t)=t+x$ and $r_y(t)=t+y$. Always-permitted edges are $e,a$, candidate edges are $b,c$, and reference edges are $e=b=c=1$ and $a(t)=-t$. Take original edges identical to reference edges (identity core reselection). Take two faces given by the actual composition equalities $e\circ b=r_x$ and $e\circ a\circ b\circ a\circ c=r_y$, both with identity designated comparison morphisms, and no $3$-cells.

Writing corrected operations as $e_u(t)=t+u$, $a_h(t)=-t+h$, $b_z(t)=t+z$, and $c_v(t)=t+v$, the actual composites on the left-hand sides of the two faces are $t+u+z$ and $t+u-z+v$, respectively (in the second, $a_h(b_z(a_h(c_v(t))))=-(-(t+v)+h+z)+h=t+v-z$, so $h$ cancels and the sign of $z$ flips). Hence the differentials and defect are

```math
d^0=0,\qquad d^1(u,h,z,v)=(u+z,u-z+v),\qquad\delta=(-x,-y).
```

Setting $d=y-x$, all solutions to $d^1(u,h,z,v)=-\delta$ are $(u,h,z,v)=(x-z,h,z,d-z)$. Repair recovery for each permitted scope is shown in the table below, with trivial automorphism group for every existing repair.

| Permitted scope | Coordinates of all actual repairs | Objects = Iso classes |
| --- | --- | --- |
| $\varnothing$ | $(x,h,0,0)$ when $d=0$ | $3$ if $d=0$, else $0$ |
| $\{b\}$ | $(x-d,h,d,0)$ | $3$ |
| $\{c\}$ | $(x,h,0,d)$ | $3$ |
| $\{b,c\}$ | $(x-z,h,z,d-z)$ | $9$ |

Here $h$ and (in the last row) $z$ range arbitrarily over $\mathbb F_3$. The counts of repairs across all inputs $(x,y)\in\mathbb F_3^2$ are:

| $(x,y)$ | $d$ | $\varnothing$ | $\{b\}$ | $\{c\}$ | $\{b,c\}$ |
| --- | --- | --- | --- | --- | --- |
| $(0,0)$ | 0 | 3 | 3 | 3 | 9 |
| $(0,1)$ | 1 | 0 | 3 | 3 | 9 |
| $(0,2)$ | 2 | 0 | 3 | 3 | 9 |
| $(1,0)$ | 2 | 0 | 3 | 3 | 9 |
| $(1,1)$ | 0 | 3 | 3 | 3 | 9 |
| $(1,2)$ | 1 | 0 | 3 | 3 | 9 |
| $(2,0)$ | 1 | 0 | 3 | 3 | 9 |
| $(2,1)$ | 2 | 0 | 3 | 3 | 9 |
| $(2,2)$ | 0 | 3 | 3 | 3 | 9 |

Splitting into region $U$ containing the first face and region $V$ containing the second face, the shared edges are $e,b$. The public relation of $U$ is $u+z=x$, that of $V$ is $u-z+v=y$, and the internal kernel $N_V$ of $V$ retains the free parameter $h\in\mathbb F_3$. Retaining this internal degree of freedom after matching shared values recovers all repairs without omission.

Computing the global dual classification (Theorem 11.8) gives

```math
D=\begin{pmatrix}1&0\\1&0\end{pmatrix},\quad
E_b=\binom1{-1},\quad E_c=\binom01,\quad
q(r_1,r_2)=r_2-r_1,\quad o=d,\quad B_b=B_c=1.
```

Hence for $d\ne0$, the support of a nonzero dual witness is $\{b,c\}$, and the minimal repairable scopes are $\{b\}$ and $\{c\}$. When $d=0$, the unique minimal scope is $\varnothing$. For a value update $(x,y):(0,0)\mapsto(0,1)$, one updates only the right-hand side using the same structure matrices; taking $h=0$, the repairs for the two minimal scopes are $(2,0,1,0)$ and $(0,0,0,1)$.

For comparison, changing the linear part of edge $a$ to the identity so that $a_h(t)=t+h$ turns the second equation into $u+2h+z+v=y$. All solutions are then $(u,h,z,v)=(x-z,2(d-v),z,v)$, and the repair counts for the four scopes across all inputs are $1,3,3,9$. Here the matrix $\left(\begin{smallmatrix}1&0\\1&2\end{smallmatrix}\right)$ for always-permitted edges is invertible, so $\mathsf O=0$ and the minimal scope is always empty. This is a structural change distinct from a defect-only value update.

Also, subdividing the original $a(t)=-t$ via a new internal vertex $m$ into $a_{1,\alpha}(t)=t+1+\alpha$ and $a_{2,\beta}(t)=-t+1+\beta$ gives composite $a_{2,\beta}a_{1,\alpha}(t)=-t+\beta-\alpha$. Replace both occurrences of $a$ in the second face, leaving $m$ unfixed. The contraction of Theorem 11.12 is $h=\beta-\alpha$, complete recovery is $(\alpha,\beta)=(r,h+r)$ for arbitrary $r\in\mathbb F_3$, and re-identification at the new vertex adds the same value to both components. Object counts across the four scopes increase to $9,9,9,27$ (for $d=0$) or $0,9,9,27$ (for $d\ne0$), while isomorphism class counts match the table above identically, automorphisms remain trivial, and $o,B_e$ and minimal scopes are preserved.

**Example 11.15 (Scoped descent).**
Take $A=\mathbb F_3$, the two-edge path $p\xrightarrow{e_1}w\xrightarrow{e_2}q$, fixed part $P=\{p,q\}$, identity reference edges, no faces, and both $e_1,e_2$ as candidate edges. For repairs $(\tau_u,\tau_v)$, $d^1=0$, and re-identification at vertex $w$ acts as $d^0t=(t,-t)$.

| Permitted scope | Objects | Iso classes | Automorphisms |
| --- | --- | --- | --- |
| $\varnothing$ | 1 | 1 | trivial |
| $\{e_1\}$ | 3 | 3 | trivial |
| $\{e_2\}$ | 3 | 3 | trivial |
| $\{e_1,e_2\}$ | 9 | 3 | trivial |

When both candidates are permitted ($\{e_1,e_2\}$), the sum $u+v$ classifies isomorphism classes. However, forbidding either edge forces $t=0$ by the fixed condition on that edge. In particular, when both candidates are forbidden ($S=\varnothing$), the global groupoid and both one-edge local groupoids are one-point groupoids, yet the overlap is the single vertex $w$, whose groupoid is $BA$. Consequently, the ordinary homotopy pullback $*\times^h_{BA}*$ returns the discrete set $A$ ($3$ points), disagreeing with the single global point, because extending an arbitrary overlap re-identification would move forbidden edges. Theorem 11.7 strictly matches shared vertex morphisms as well and recovers every entry of the table verbatim.

**Example 11.16 (Necessity of retaining morphisms).**
Take $A=\mathbb F_3^2$, empty fixed part, and the two-edge loop
$e_u:s\to t,\ e_u(x)=x+u$ and $f_v:t\to s,\ f_v(x)=Tx+v$,
both as candidate edges, with references $u=v=0$ and no faces. The solution space is $A^2$, and re-identification acts as

```math
d^0(b_s,b_t)=(b_t-b_s,b_s-Tb_t),\qquad
w=v+Tu\longmapsto w+(1-T)b_s.
```

When both candidates are permitted, one can re-identify to $u=0$, so isomorphism classes are $\mathop{\mathrm{coker}}\nolimits(1-T)$ and the automorphism group is $\ker(1-T)$. Comparing the shear map $T(x,y)=(x+y,y)$ with the identity $T=1$, even though both have solution space $A^2$, their isomorphism class counts and automorphism groups differ as follows:

| Permitted scope | Objects | Shear iso classes | Identity iso classes |
| --- | --- | --- | --- |
| $\varnothing$ | 1 | 1 | 1 |
| $\{e\}$ | 9 | 3 | 9 |
| $\{f\}$ | 9 | 3 | 9 |
| $\{e,f\}$ | 81 | 3 | 9 |

For the shear, $(1-T)(x,y)=(-y,0)$ has $1$-dimensional kernel and image, so the automorphism group is $\mathbb F_3$ for every scope; for the identity, it is $A$ for every scope. Each one-edge local groupoid is equivalent to $BA$, the overlap is $B(A\oplus A)$, and the restriction maps are $b\mapsto(b,b)$ and $b\mapsto(Tb,b)$. Taking isomorphism classes $\pi_0$ locally first would leave only a single point, making it impossible to recover the $3$ or $9$ isomorphism classes when all candidates are permitted. Moreover, for $S=\varnothing$, the ordinary homotopy pullback returns $3$ copies of $B\mathbb F_3$ or $9$ copies of $BA$, whereas globally there is $1$ copy of $B\mathbb F_3$ or $1$ copy of $BA$, respectively.

**Example 11.17 (Subdivision and fixed conditions).**
Take $A=\mathbb F_3$, fixed vertex $p$, always-permitted loop $a_h(t)=-t+h$, and candidate loop $b_z(t)=t+z$. Take one face comparing path $b\circ a\circ a$ with the empty path, with designated comparison $\tau_{-1}$. Then $\delta=-1,d^0=0,d^1(h,z)=z$, so when $b$ is permitted there are $3$ repairs ($z=1$, $h$ arbitrary). Subdividing reference edge $a$ into $a_{1,u}(t)=t+1+u$ and $a_{2,v}(t)=-t+1+v$ without fixing the new vertex gives $d'^0t=(t,t,0)$ and $d'^1(u,v,z)=z$.

| Permitted scope | Pre-subdivision Obj / Iso | Post-subdivision Obj / Iso | Input with new vertex also fixed |
| --- | --- | --- | --- |
| $\varnothing$ | 0 / 0 | 0 / 0 | 0 / 0 |
| $\{b\}$ | 3 / 3 | 9 / 3 | 9 / 9 |

Complete recovery is $(u,v)=(r,h+r)$, and all existing repairs have trivial automorphisms. Fixing the new vertex as well destroys the re-identifications connecting them; the $9$ isomorphism classes in the rightmost column demonstrate that leaving the new vertex unfixed is indispensable in Theorem 11.12.

**Example 11.18 (Relative obstructions and specified local solutions).**
Take $A=\mathbb F_2$ and three parallel edges $e,a,b:s\to t$, fixing both vertices $s,t$ and the two edges $a,b$. Set the fixed edge operations to $a=\tau_{b_1},b=\tau_{b_2}$, reference edge $e=1$, always-permitted edge $e$, and empty candidate set. Taking identity designated comparisons for the two faces $e=a$ and $e=b$ gives $d^0=0,d^1u=(u,u),\delta=(-b_1,-b_2)$. On the local regions $U,V$ consisting of one face each, the unique local repairs are $u_U=b_1$ and $u_V=b_2$, respectively.

| $(b_1,b_2)$ | Local repairs | Global repair | Objects = Iso classes |
| --- | --- | --- | --- |
| $(0,0)$ | $(0,0)$ | $u=0$ | 1 |
| $(0,1)$ | $(0,1)$ | none | 0 |
| $(1,0)$ | $(1,0)$ | none | 0 |
| $(1,1)$ | $(1,1)$ | $u=1$ | 1 |

Identifying relative cohomology $H^2(K,P)=A^2/\mathop{\mathrm{diag}}\nolimits A$ with $A$ via $[(r_1,r_2)]\mapsto r_1-r_2$, the designated obstruction class is $b_2-b_1$. The overlap $W$ is the edge $e$ with both endpoints fixed, so $H^1(W,P_W)=A$ while both local $H^1$'s vanish; hence the integration obstruction group is $\Omega=A$, and the difference of local solutions matches $b_2-b_1$. Dropping the fixed conditions makes $d^1(u,a,b)=(u-a,u-b)$ surjective, so absolute cohomology is $H^2(K)=0$. Thus obstructions must be computed in the relative complex incorporating the fixed actual operations.

**Problem 11.19 (Repairs with non-abelian projection kernels).**
For towers with non-abelian projection kernels or nonlinear primitive operations, construct the generation and comparison of the totality of repairs preserving the same fixed edges, candidate names, and all vertex re-identifications. Replace the additive Equation (11.3) by actions via actual composition, and simultaneously obtain overlap isomorphisms, triple coherence, and comparisons along internal replacements and value updates. The abelian results of this chapter hand off actual actions and designated obstructions to Chapter 12, symbolic equations to Chapter 21, and repair groupoids and reconstruction maps for all permitted scopes to [Chapter 22](../ch22-reconstruction-from-local-models/). [Chapter 21](../ch21-repair-and-observation/) derives information conditions needed for existence testing and numerical corrections from the same primitive inputs, fixed parts, and permitted scopes.

As a related construction, [Proposition 12.18](../ch12-deformations-and-obstructions/) gives monodromy and correction formulas for non-abelian overlap isomorphisms and glues local realizations under effective descent, corresponding to the overlap and triple-coherence aspects of this problem. Generating repair groupoids preserving fixed edges, candidate names, and permitted scopes from projection kernels, replacing the additive Equation (11.3) by non-abelian actions, and constructing comparisons along internal replacements and value updates all remain part of this open problem. Example 12.22 illustrates differing responses to future requirements at nonlinear repair points, rather than generating this repair groupoid.

## 11.10 Comparison of Primitive Operations and Fibers of Designated Repairs

When transporting repairs to another presentation, we retain not only the image of the defect, but also which corrections and which re-identifications realize that image. We first generate this comparison from actual operations.

**Construction 11.20 (Generating scoped comparisons from primitive operations).**
On the same typed cellular presentation $K$, fixed part $P$, always-permitted edges $E_0$, and candidate names $\mathsf E$, take two towers of categories satisfying Setup 11.1, marking the second with primes. Suppose three functors $T_{\mathcal E},T_{\mathcal B},T_{\mathcal D}$ between the towers satisfy

```math
p'T_{\mathcal E}=T_{\mathcal B}p,\qquad
q'T_{\mathcal B}=T_{\mathcal D}q
```

and send the designated objects, original edges, core reselections, reference lifts, and designated face comparisons to the corresponding primed data. These are conditions imposed on operations and comparison morphisms.

Let $\phi_v:A_v\to A'_v$ be the group homomorphism obtained by restricting $T_{\mathcal E}$ to the projection kernel at each vertex. Applying the functor to Equation (11.1) and using uniqueness of opcartesian factorization in the second tower yields
$\phi_t\rho_e=\rho'_e\phi_s$.
Equation (11.2) likewise gives $\delta'_f=\phi_{t(f)}\delta_f$. Applying $\phi_v$ at the target vertex of each cell coordinate defines

```math
F:C_{\mathrm{fix}}^\bullet\longrightarrow C_{\mathrm{fix}}'^\bullet,
\qquad F\delta=\delta'.
```

Induction on path length gives $\phi_{t(w)}T_w(h)=T'_w(F^1h)$. Hence $F$ commutes with the vertex differences, path differences, and face-rewrite sums of Equation (11.3), so $d'F=Fd$, and zero components on fixed cells are preserved.

For any $S\subseteq\mathsf E$ using the same candidate names, $F^1(C_S^1)\subseteq C_S'^1$. Moreover, if $b\in C_S^0$, then $d'F^0b=F^1d^0b\in C_S'^1$, so $F^0b\in C_S'^0$. Thus a cochain map $F_S:C_S\to C'_S$ compatible with every scope is generated from the comparison of primitive operations. On actual operations it acts as

```math
T_{\mathcal E}(L_e^h)=\iota'_t(\phi_th_e)\widetilde L'_e,
\qquad T_{\mathcal E}(\iota_v(b_v))=\iota'_v(\phi_vb_v).
```

Hence the repair comparison through the reconstruction of Theorem 11.5 is $h\mapsto F_S^1h$ on objects and $b\mapsto F_S^0b$ on all morphisms. Composition of comparisons and scope inclusions both commute with these coordinate formulas. Comparisons renaming cells are handled by first identifying via the typed bijection and applying the same construction.

As an example of a primitive operation changing the cellular presentation, one can also use the contraction of internal edge subdivision from Theorem 11.12: restriction to old vertices in degree $0$, $h_e=h_2+\rho_2h_1$ in degree $1$, and the face and $3$-cell correspondences in degrees $2$ and $3$, commuting with differentials by the subdivision formulas. Candidate names and fixed parts are preserved, transporting actual two-edge composites and all vertex re-identifications. The same criterion below applies to composites of this contraction with the tower-functor comparisons above.

**Theorem 11.21 (Homotopy fiber over a designated repair).**
Let $F:C\to D$ be a cochain map of non-negatively graded complexes of abelian groups, $\delta\in Z^2(C)$, and $k\in D^1$ a specified target repair with $d_Dk=-F^2\delta$. Write $\mathscr R_C(\delta)$ for the repair groupoid with objects $d_Ch=-\delta$ and morphisms $a:h\to h+d_Ca$.

The homotopy fiber of $\mathscr R_C(\delta)\to\mathscr R_D(F\delta)$ over $k$ is the groupoid with objects and morphisms

```math
(h,b),\qquad d_Ch=-\delta,\quad F^1h+d_Db=k,\qquad
a:(h,b)\longrightarrow(h+d_Ca,b-F^0a).
```

Here $b$ is a re-identification from the image repair to $k$, and the morphism formula is the commutativity of the triangle with that re-identification. Using the sign conventions of Section 16.2,
$\mathrm{Cone}(F)^n=D^n\oplus C^{n+1}$, $d(y,x)=(d_Dy+Fx,-d_Cx)$,
we have

```math
\mathscr R_C(\delta)\mathbin{\times^h}_{\mathscr R_D(F\delta)}\{k\}
\ne\varnothing
\iff [(k,\delta)]=0\in H^1(\mathrm{Cone}(F)).
```

When nonempty, its set of isomorphism classes is an $H^0(\mathrm{Cone}(F))$-torsor, and the automorphism group of each object is $H^{-1}(\mathrm{Cone}(F))$.

**Proof.**
We have $d(k,\delta)=(d_Dk+F\delta,-d_C\delta)=0$. A degree-$0$ element $(b,h)$ of the cone having differential $(k,\delta)$ is equivalent to the two displayed correction equations, so nonemptiness of the fiber coincides with vanishing of the class. The difference of two objects is a closed degree-$0$ element of the cone, and adding any closed element gives another object. Meanwhile, the difference changed by a morphism $a$ is
$(-F^0a,d_Ca)=-d(0,a)$.
Hence the group acting freely and transitively on isomorphism classes is $H^0(\mathrm{Cone}(F))$. Automorphisms are elements satisfying $d_Ca=0$ and $F^0a=0$; since the cone vanishes in degree $-2$ for non-negative complexes, this is precisely $H^{-1}(\mathrm{Cone}(F))$. □

**Theorem 11.22 (Comparison of all repairs and all re-identifications).**
For a cochain map $F:C\to D$ of non-negatively graded complexes of abelian groups, the following two conditions are equivalent:

1. For every $\delta\in Z^2(C)$, $\mathscr R_C(\delta)\to\mathscr R_D(F\delta)$ is an equivalence of categories.
2. $H^0(F)$ and $H^1(F)$ are isomorphisms, and $H^2(F)$ is injective.

**Proof.**
Assume condition 2. If a target repair $k$ exists, then $H^2(F)[\delta]=0$, so by injectivity $\delta$ lies in the image of the differential and a source repair $h_0$ exists. The difference $k-Fh_0$ is closed; by surjectivity of $H^1(F)$, write $k-Fh_0=Fz+d_Db$ with $z\in Z^1(C)$ and $b\in D^0$. Then the image of $h_0+z$ is isomorphic to $k$, proving essential surjectivity.

Next take any two source repairs $h,h'$ and a morphism $a'$ between their images. Since $F(h'-h)=d_Da'$, injectivity of $H^1(F)$ writes $h'-h=d_Ca_0$. Then $a'-Fa_0\in H^0(D)$, so surjectivity of $H^0(F)$ gives $c\in H^0(C)$ with $Fc=a'-Fa_0$. Setting $a=a_0+c$ gives a desired morphism with $Fa=a'$. The difference of any two such morphisms lies in $\ker H^0(F)=0$, proving uniqueness. Thus all $\mathrm{Hom}$ sets are bijective, yielding an equivalence of categories. If the target is empty, the source is empty by existence of the functor.

Conversely, assume condition 1. For $\delta=0$, the isomorphism classes of the repair groupoid and the automorphism group of the zero repair are $H^1(C)$ and $H^0(C)$, respectively; since the comparison induces the group homomorphisms $H^1(F),H^0(F)$, categorical equivalence implies both are isomorphisms. Finally, represent any $[\delta]\in\ker H^2(F)$ by a closed element; a target repair exists, so essential surjectivity gives a source repair, whence $[\delta]=0$. This proves injectivity. □

Applying condition 2 to $F_S$ of Construction 11.20 recovers actual repairs and all vertex re-identifications for the same fixed part and same permitted scope as an equivalence of categories. Objects, isomorphisms, and automorphisms recovering a designated target repair $L'^k$ are reconstructed from the groups of Theorem 11.21, with $h$ and $a$ acting as actual modifications and re-identifications via Equation (11.3). This conclusion applies to primitive comparisons between repair complexes; recovery from the diagnostic complexes $D_q$ asked about in [Problem 16.18](../ch16-diagnostic-families/) requires separately constructing a comparison that also preserves the degree of re-identifications. Note that the quantification in asserting necessity ranges over all $\delta$ in Theorem 11.22; one cannot deduce low-degree conditions merely from an empty repair groupoid for a single specific actual defect.

## 11.11 Dual Cycles of Frozen Scopes

When the permitted scope is narrowed, the lost degrees of freedom in repair isomorphism classes correspond precisely to dual cycles supported on the frozen edges.

**Theorem 11.23 (Scope freezing and the dual exact sequence).**
For the same scoped complex, set $V=C_{\mathsf E}^1$, $G=\mathop{\mathrm{im}}d^0$, $Z=\ker d^1$, and $U=C_S^1$. We treat the cases where coefficients are finite-dimensional spaces over a field $k$ with $k$-linear kernel transports $\rho_e$, or finite abelian groups annihilated by a common positive integer $m$. In the former case the differentials of Equation (11.4) are $k$-linear and we write $A^\vee=\mathop{\mathrm{Hom}}_k(A,k)$; in the latter we write $A^\vee=\mathop{\mathrm{Hom}}(A,\frac1m\mathbb Z/\mathbb Z)$. Write $W^\perp=\{\chi\in V^\vee:\chi(W)=0\}$ for the annihilator of $W\subseteq V$.

Then $H_S=H^1(C_S)$ embeds naturally as a subgroup of $H=H^1(C_{\mathsf E})$, and

```math
H_S=\frac{Z\cap U}{G\cap U}\hookrightarrow\frac ZG=H,
\qquad
0\longrightarrow
\frac{G^\perp\cap U^\perp}{Z^\perp\cap U^\perp}
\longrightarrow H^\vee\longrightarrow H_S^\vee\longrightarrow0
```

is exact. Here $U^\perp$ consists of dual cochains supported on frozen edges, $G^\perp=\ker((d^0)^\vee)$ consists of dual cycles, and $Z^\perp=\mathop{\mathrm{im}}((d^1)^\vee)$ is the image of the dual differential. Hence the left term of the exact sequence is the group of dual cycles supported on the frozen part modulo dual boundaries supported on the same part.

**Proof.**
By the preimage definition in Equation (11.4), $d^0(C_S^0)=G\cap U$. An element of $Z\cap U$ vanishes in $Z/G$ precisely when it lies in $G\cap U$, yielding the initial injection.

The duality used here preserves short exact sequences. Over a field, linear functionals extend by extending a basis. For finite abelian groups, characters on a subgroup extend one generator at a time: if an added element $x$ has order $n\mid m$ and order $l\mid n$ modulo the subgroup, then the already-defined value $\chi(lx)$ is annihilated by $n/l$, so one can choose $y$ of order dividing $n$ with $ly=\chi(lx)$ and set $\chi(x)=y$; finitely many extensions yield a character on the whole group. Since the dual of a finite cyclic group has the same order as the group, induction along short exact sequences yields $|A^\vee|=|A|$ and shows that duals separate nonzero elements.

Consequently, annihilators satisfy $(A+B)^\perp=A^\perp\cap B^\perp$ and $(A\cap B)^\perp=A^\perp+B^\perp$ (the latter by applying duality twice to the former). Therefore

```math
H^\vee=G^\perp/Z^\perp,\qquad
H_S^\vee=(G^\perp+U^\perp)/(Z^\perp+U^\perp).
```

The restriction map surjects onto the quotient on the right with kernel $(G^\perp\cap U^\perp)/(Z^\perp\cap U^\perp)$. Moreover, that the image of the dual differential equals $Z^\perp$ follows from extending functionals on $V/Z\simeq\mathop{\mathrm{im}}d^1$ to $C^2$, and the cycle formula follows from the definition. □

The left term of this exact sequence identifies with $(H/H_S)^\vee$, allowing one to read off the degrees of freedom of isomorphism classes lost by freezing a scope as dual cycles. Meanwhile, the reduction in re-identification **parameters** is measured by $C_{\mathsf E}^0/C_S^0$, whereas each repair's automorphism group $H^0(C_S)=H^0(C_{\mathrm{fix}})$ is independent of scope by Theorem 11.5. The relation between these two quantities and the information needed for feasibility testing is computed by the three-term conservation law of Chapter 21.

## 11.12 Impossibility Witnesses from Partial Observation and Environment-Independent Replacement

**Theorem 11.24 (Preservation of impossibility witnesses from closed subpresentations).**
Take an observed finite closed subpresentation $K_C$ contained in a full presentation $K_F$. Impose the cellwise conditions of Setup 11.1, here relaxing finiteness of the presentation so as to also allow infinite full presentations in which every path and every rewrite sequence is finite. Assume the primitive operations, kernel transports, designated comparisons, and fixed conditions agree on $K_C$, and that restricting any correction permitted by the full scope $S_F$ yields a correction permitted by the local scope $S_C$.

Generate differentials $d_C,d_F$ and defects $\delta_C,\delta_F$ from each presentation by Construction 11.2, and permitted correction groups $C^1_{C,S_C},C^1_{F,S_F}$ by Section 11.1 and Equation (11.4) (even for an infinite presentation, each coordinate formula in the direct product reads only finite paths and rewrite sequences, so it is well-defined). Then coordinate restriction $r^i$ satisfies

```math
r^2\delta_F=\delta_C,\qquad
 r^2d_F^1=d_C^1r^1,\qquad r^1(C^1_{F,S_F})\subseteq C^1_{C,S_C}.
```

Therefore,

```math
[\delta_C]\ne0\text{ in }C^2_{C,\mathrm{fix}}/d_C^1(C^1_{C,S_C})
 \quad\Longrightarrow\quad
 [\delta_F]\ne0\text{ in }C^2_{F,\mathrm{fix}}/d_F^1(C^1_{F,S_F}).
```

In particular, when local kernels are finite-dimensional vector spaces over a field $k$ with $k$-linear kernel transports, if $[\delta_C]\ne0$, one can construct a $k$-linear functional $\lambda:C^2_{C,\mathrm{fix}}\to k$ satisfying $\lambda d_C^1(C^1_{C,S_C})=0$ and $\lambda(\delta_C)\ne0$. Then $\lambda r^2$ is an additive homomorphism serving as an impossibility witness for every such full presentation; if the global data are also linear over the same $k$, it is a $k$-linear functional as well.

**Proof.**
A closed subpresentation contains the paths of every face and all dependency cells of every rewrite. Hence computing the defect extraction Equation (11.2) and transport-sum Equation (11.3) locally agrees with computing them globally and reading off the local coordinates. Zero conditions on fixed parts are preserved under restriction. Inclusion of permitted corrections is a hypothesis—in Equation (11.4), this amounts to checking edge by edge that no edge permitted globally is forbidden locally.

If a global repair $h\in C^1_{F,S_F}$ exists, then
$0=r^2(\delta_F+d_F^1h)=\delta_C+d_C^1r^1h$,
so a local repair also exists; the contrapositive is the stated implication. For the dual witness,
$(\lambda r^2)d_F^1h=\lambda d_C^1r^1h=0$
and $(\lambda r^2)(\delta_F)=\lambda(\delta_C)\ne0$. When local kernel transports are linear, $d_C^1(C^1_{C,S_C})$ is a subspace; choosing a basis of the quotient containing $[\delta_C]$, assigning value $1$ to $[\delta_C]$ and $0$ to the other basis elements, and composing with the quotient map yields $\lambda$. Surjectivity of restriction is used at no stage. □

Attempting to transport an impossibility witness $0\cdot h=1$ obtained by forbidding corrections locally into a global problem $y=1$ where a newly permitted correction $y$ is allowed violates the hypotheses of this theorem: one needs not only agreement of observed values, but also compatibility of permitted corrections and differentials. Nor are sheaf restrictions surjective in general: for the constant sheaf $k$ on the real line, restriction from a connected open set to an open subset with two connected components is the diagonal map $k\to k^2$, which is not surjective.

**Corollary 11.25 (Environment-independent replacement via shared declarations).**
Let an internal presentation $U$ and an external presentation $V$ form a closed cover $K=U\cup V$ of a full presentation with shared part $W=U\cap V$, containing all cells including isolated vertices and always-permitted edges. Assume every primitive Law, fixed condition, and permission condition of the whole is contained in either $U$ or $V$, and keep all shared operations and re-identifications in $W$.

For the functors to the shared part from the scoped repair groupoids generated from these primitive inputs, any internal replacement $U\rightsquigarrow U'$ satisfying the strict conditions of Theorem 11.9 preserves the assembled repair groupoid up to equivalence for every exterior $V$ satisfying the conditions above and every permitted scope. In affine families comparing only repair existence, agreement of shared relations as in Proposition 11.10 is sufficient, and is also necessary for external families containing one-point environments.

**Proof.**
Extract local repairs and re-identifications as families of edge and vertex values. Whenever two families agree on $W$, taking the value of each cell from whichever side contains it uniquely determines a global family of values. Because each Law, fixed condition, and permission condition can be checked within one of the two presentations, this family is a global repair. Conversely, restricting a global repair yields such a matching pair, and the two operations are mutually inverse. Morphisms glue identically from agreement of shared vertex components. Hence from primitive inputs we construct an isomorphism between the global repair groupoid and the strict pullback over the shared part.

Applying the functors, quasi-inverses, unit, and counit of Theorem 11.9 yields an equivalence for any fixed exterior. This includes actual presentation isomorphisms that are the identity on the shared part, as well as replacements constructed from internal edge subdivision in Section 11.8. For existence in affine families, the condition is nonemptiness of the intersection of the internal-variable-eliminated shared relation with the external shared relation, to which Proposition 11.10 applies. □

This shared-declaration condition is necessary to preserve dependencies of Laws. For example, if a Law $x=y$ is imposed on an internal value $x$ and an external value $y$, replacing the shared part by an empty shared part that publishes neither would erroneously glue locally possible values $x=0,y=1$. Using dependency-preserving contexts from Chapter 3 and the closed subpresentations of this chapter ensures that whichever side contains the Law retains both required declarations.


[Previous Chapter](../ch10-descent-of-realizations-and-changes/) · [Overall Structure](../) · [Next Chapter](../ch12-deformations-and-obstructions/)
