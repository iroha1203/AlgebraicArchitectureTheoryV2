---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 15: Generated Comparisons and Normalization"
heading: "Chapter 15: Generated Comparisons and Normalization"
eyebrow: "Part V · Chapter 15"
abstract: "Constructs generated Beck–Chevalley comparison mates along commutative squares of adjoint transports, formalizes idempotent normalization in the Karoubi envelope, and classifies preservation, reflection, lifts, and information loss."
description: "Chapter 15 of the AAT/SHIGURE monograph: Beck–Chevalley mates, idempotent normalization and Karoubi envelopes, naturality with changes, reflection and torsors of compatible lifts, 2-fibers of non-invertible changes, and endpoint observation kernels."
order: 120
llmsLabel: "AAT Ch. 15: Generated Comparisons and Normalization"
sourcePath: "docs/aat/algebraic_geometric_theory/part_5/chapter_15_generated_comparisons_and_normalization.md"
---

The path that transports first and restricts second and the path that restricts first and transports second are not automatically equal even when their sources and targets agree; one must construct a comparison morphism connecting them.
Furthermore, when normalization by quotients or idempotents is combined with such comparisons, what a comparison essentially preserves is the image part of the idempotent.
In this chapter, we sharply distinguish the two stages of generated comparison and idempotent normalization, and analyze the structure of preservation, reflection, and all lifts of changes.
We carry out the discussion while retaining all morphisms of the semantic category (including non-invertible ones), applying group-theoretic classification to their invertible automorphism part.

## 15.1 Two Paths and Canonical Comparison

First, from the adjoint transport and restriction functors prepared in Chapter 14, we construct the canonical comparison (Beck–Chevalley mate) linking the two paths along a commutative square.

**Setting 15.1 (Commutative square with adjunctions).**
In the base category of exact readings constructed in [Chapter 14](../ch14-transport-along-readings/), or in the base category $(\mathbb T,R)$ of multilinear equational theories and coefficients, take a commutative square

```math
\begin{array}{ccc}
b_{12}&\xrightarrow{p_2}&b_2\\
{\scriptstyle p_1}\downarrow&&\downarrow{\scriptstyle s_2}\\
b_1&\xrightarrow{s_1}&b_0
\end{array}
\qquad s_1p_1=s_2p_2.
```

For each edge $u$, write $L_u$ for the forward functor and $R_u$ for the backward functor.
The adjunction $L_u\dashv R_u$ used here is constructed from one of the following:

- The name-restoring Hom-correspondence of Theorem 14.5 (in the case of exact readings).
- The balanced-map Hom-correspondence of Lemma 14.6a (in the case of base changes).
- The Hom-correspondence from generators and relations of Construction 14.6b (in the case of interpretations of equational theories).
- The mixed composition of Proposition 14.6c (in the case combining interpretations and base changes).

Note that in the latter base category containing coefficient edges, we use the class of theories specified in Lemma 14.6a, including that every sort is a variable module sort (for theories containing general positive existential formulas, the counterexample at the end of Construction 14.6b shows that the same method cannot supply an adjunction).

Write $\eta^u:1\to R_uL_u$ for the unit and $\varepsilon^u:L_uR_u\to1$ for the counit of the adjunction for each edge $u$.
From the composition comparisons of transport, define the natural isomorphism $\Sigma$ and the functors $D,V$ representing the two paths by

```math
\Sigma:L_{s_2}L_{p_2}\xrightarrow{\sim}L_{s_1}L_{p_1},\qquad
D=L_{p_2}R_{p_1},\quad V=R_{s_2}L_{s_1}:
\mathcal A_{b_1}\longrightarrow\mathcal A_{b_2}.
```

Here $\Sigma=c_{s_1,p_1}^{-1}c_{s_2,p_2}$, where the targets of the direct transports are identified by commutativity of the square $s_1p_1=s_2p_2$. For the composition comparison $c$, we use the comparison of Proposition 14.6 for exact readings and the comparison of Proposition 14.6c for mixtures of interpretations and coefficients.

**Theorem 15.2 (Generated Beck–Chevalley comparison).**
Under Setting 15.1, the following composite defines a natural transformation $\alpha:D\Rightarrow V$:

```math
DX\xrightarrow{\eta^{s_2}_{DX}}R_{s_2}L_{s_2}DX
\xrightarrow{R_{s_2}\Sigma_{R_{p_1}X}}
R_{s_2}L_{s_1}L_{p_1}R_{p_1}X
\xrightarrow{R_{s_2}L_{s_1}\varepsilon^{p_1}_X}VX.
```

This mate $\alpha$ is uniquely determined by the natural isomorphism $\Sigma$ and the two adjunctions, and corresponds coherently when the choices of adjunctions and transports are replaced by their canonical isomorphisms.
In particular, when every edge is an exact transport, $\alpha$ is a natural isomorphism.

**Proof.**
Since each arrow in the composite is a natural transformation or the image of one under a functor, the composite $\alpha$ is also a natural transformation.

To verify uniqueness, apply the Hom-bijections of $L_{s_2}\dashv R_{s_2}$ and $L_{p_1}\dashv R_{p_1}$ in succession.
Composing the component of a natural transformation $L_{s_2}L_{p_2}\to L_{s_1}L_{p_1}$ at $R_{p_1}X$ with the counit $\varepsilon^{p_1}_X$ on the right and transposing back using the unit $\eta^{s_2}$ of the left-hand adjunction yields precisely the composite formula above.
The inverse operation inserts the unit $\eta^{p_1}$ and applies the left-hand counit $\varepsilon^{s_2}$. Both round trips equal the identity by the triangle identities of the adjunctions.
Hence this correspondence between natural transformations is a bijection, from which uniqueness of the mate $\alpha$ follows. Replacing each adjunction by a natural isomorphism compatible with its Hom-correspondence yields the same element under this bijection.

Finally, when every edge is an exact transport, the units and counits of Theorem 14.5 as well as $\Sigma$ are all invertible, so composing the inverses of the three arrows above in reverse order yields the inverse natural transformation $\alpha^{-1}$. $\square$

**Pasting squares.**
The mate constructed directly from the large square obtained by pasting two commutative squares coincides with the comparison obtained by composing the mates of the individual squares.
Indeed, transporting both back to forward natural transformations via the Hom-bijection above, the intermediate units and counits cancel by the triangle identities, reducing both to the same composition comparison of Proposition 14.6 or Proposition 14.6c. The same calculation holds for identity squares.
Thus we obtain a comparison of the two paths not only on objects, but also on every semantic morphism $h:X\to X'$, accompanied by the commutativity equation $V(h)\alpha_X=\alpha_{X'}D(h)$.

Note that even when the forward comparison $\Sigma$ is invertible, the mate $\alpha$ generated from it need not be an isomorphism. The following example is a typical instance.

**Example 15.2a (A square mixing a non-invertible interpretation and coefficients).**
Take the interpretation $u$ from the theory $\mathbb T_{\mathrm{mod}}$ of modules with no operations to the theory $\mathbb T_{\mathrm{alg}}$ of unital associative algebras.
Then the left adjoint of Construction 14.6b is the tensor algebra

```math
L_u^R(M)=T_R(M)=\bigoplus_{n\ge0}M^{\otimes_Rn}.
```

Indeed, any linear map $M\to A$ extends uniquely to a unital algebra homomorphism sending pure tensors to products of their images.
As the commutative square in the base, take $u$ for the top and bottom edges and a ring morphism $b:R\to R'$ for the left and right edges. That is, the four corner objects are $b_{12}=(\mathbb T_{\mathrm{mod}},R)$, $b_2=(\mathbb T_{\mathrm{alg}},R)$, $b_1=(\mathbb T_{\mathrm{mod}},R')$, and $b_0=(\mathbb T_{\mathrm{alg}},R')$.
Then $\Sigma$ is the natural isomorphism of Proposition 14.6c that multiplies tensor coefficients.

For any $R'$-module $X$, the mate $\alpha_X$ is given by

```math
\alpha_X:T_R(U_bX)\longrightarrow U_bT_{R'}(X),\qquad
x_1\otimes_R\cdots\otimes_Rx_n\longmapsto
x_1\otimes_{R'}\cdots\otimes_{R'}x_n,
```

and in degree $0$ it is the ring morphism $b:R\to R'$.
Indeed, since the unit in Theorem 15.2 is $z\mapsto z\otimes1$ and the counit is scalar action, applying them to generators agrees with this formula; because it preserves concatenation of pure tensors and the unit, it is precisely the algebra homomorphism constructed above.
Taking $R=\mathbb Z$, $R'=\mathbb Q$, and $X=0$, the mate $\alpha_0$ is the inclusion $\mathbb Z\to\mathbb Q$, which is not an isomorphism.
Therefore, invertibility of the mate does not follow from invertibility of the mixed comparison $\Sigma$, and must be judged as a separate condition.

## 15.2 Idempotent Normalization and Images

Next, we formalize how the composite $d\alpha$, obtained by following an isomorphic comparison $\alpha:X\xrightarrow{\sim}Y$ with normalization by an idempotent $d:Y\to Y$, behaves in the original category and in the Karoubi envelope respectively.

**Definition 15.3 (Idempotents and the Karoubi envelope).**
In any category $\mathcal E$, an endomorphism $d:Y\to Y$ satisfying $d^2=d$ is called an **idempotent**.
A **splitting** of an idempotent $d$ is a pair of morphisms $Y\xrightarrow{q}Q\xrightarrow{s}Y$ satisfying $qs=1_Q$ and $sq=d$.

Define the **Karoubi envelope** (idempotent completion) $\mathrm{Kar}(\mathcal E)$ of a category $\mathcal E$ as follows:

- **Objects** are pairs $(Y,d)$ consisting of an object and an idempotent on it.
- **Morphisms** $h:(X,e)\to(Y,d)$ are morphisms $h:X\to Y$ in the original category $\mathcal E$ satisfying $h=dhe$.
- **Composition and identities**: Composition is composition in $\mathcal E$, and the identity morphism of $(Y,d)$ is $1_{(Y,d)}=d$.

The condition $h=dhe$ is equivalent to $dh=h=he$, and from these equations it follows immediately that $\mathrm{Kar}(\mathcal E)$ satisfies the axioms of a category.

If a splitting $Y\xrightarrow{q}Q\xrightarrow{s}Y$ of $d$ exists in the original category, then $q:(Y,d)\to(Q,1_Q)$ and $s:(Q,1_Q)\to(Y,d)$ are mutually inverse morphisms in $\mathrm{Kar}(\mathcal E)$.
Moreover, any idempotent $a:(Y,d)\to(Y,d)$ in the Karoubi envelope splits via the object $(Y,a)$ and the morphisms $a:(Y,d)\to(Y,a)$ and $a:(Y,a)\to(Y,d)$ in both directions.
Thus in the Karoubi envelope, even when quotients or images do not exist in the original category, the image of an idempotent can always be treated as an object.

**Theorem 15.4 (Normalization decomposition and isomorphism of images).**
For an isomorphism $\alpha:X\xrightarrow{\sim}Y$ and an idempotent $d:Y\to Y$ in a category $\mathcal E$, set

```math
\beta=d\alpha,\qquad e=\alpha^{-1}d\alpha,\qquad
\gamma=\alpha^{-1}d.
```

Then the following hold:

1. $e$ is an idempotent on $X$ ($e^2=e$).
2. $\beta$ is invertible in the original category $\mathcal E$ if and only if $d=1_Y$.
3. The same morphism $\beta$ defines an isomorphism $\beta:(X,e)\xrightarrow{\sim}(Y,d)$ in the Karoubi envelope $\mathrm{Kar}(\mathcal E)$, with inverse $\gamma:(Y,d)\to(X,e)$.

**Proof.**
First, by conjugation we have $e^2=\alpha^{-1}d\alpha\alpha^{-1}d\alpha=\alpha^{-1}d^2\alpha=e$, giving 1.

Next, we prove 2. If $\beta$ is invertible in the original category, then $d=\beta\alpha^{-1}$ is also invertible, and multiplying both sides of the idempotence equation $d^2=d$ by $d^{-1}$ yields $d=1_Y$. The converse is immediate since $\beta=\alpha$ is an isomorphism when $d=1_Y$.

Finally, we prove 3. Since $d\beta e=d(d\alpha)(\alpha^{-1}d\alpha)=d^3\alpha=d\alpha=\beta$ and $e\gamma d=(\alpha^{-1}d\alpha)(\alpha^{-1}d)d=\alpha^{-1}d^3=\gamma$, both $\beta$ and $\gamma$ are morphisms in $\mathrm{Kar}(\mathcal E)$. Computing the composites in both directions gives

```math
\gamma\beta=e=1_{(X,e)},\qquad \beta\gamma=d=1_{(Y,d)}.
```

Hence $\beta$ and $\gamma$ are mutually inverse morphisms in the Karoubi envelope. $\square$

A concrete source of idempotents in AAT is [Theorem 9.8](../ch09-quotients-symmetry-and-lifts/).
In the operational systems of that chapter, whenever there is a quotient $q:Y\to Q$ and a section $s:Q\to Y$ preserving operations and observations, the composite $d=sq$ is an idempotent in the semantic category.
Its image is closed under all operations, and quantities and observations restrict to that image. For Laws, one uses those imposed on the splitting object $Q$.
When equipping the image with new structure in a general theory, one verifies separately that domains, relations, and Laws descend to that structure.
On the other hand, even when no splitting has been explicitly constructed in the original category, the conclusion of Theorem 15.4—that $\beta$ is an isomorphism in the Karoubi envelope—always holds.

**Example 15.5 (Four points and two points).**
Take the identity as the only operation and a constant map as the observation, and consider the following isomorphism $\alpha$ between four-element sets and idempotent map $d$ ($d(0)=d(1)=0$, $d(2)=d(3)=2$):

| $x$ | $\alpha(x)$ | $d\alpha(x)$ | $e(x)$ |
| --- | --- | --- | --- |
| $x_0$ | $1$ | $0$ | $x_2$ |
| $x_1$ | $3$ | $2$ | $x_3$ |
| $x_2$ | $0$ | $0$ | $x_2$ |
| $x_3$ | $2$ | $2$ | $x_3$ |

From the table one immediately verifies $e^2=e$ and $e=\alpha^{-1}d\alpha$.
While $\beta=d\alpha$ is not injective on the entire four-element set, its restriction $\{x_2,x_3\}\to\{0,2\}$ between the images of the idempotents is a bijection.

**Application to ledgers.**
In the split ledger of Example 14.8, the quotient $q(x,y)=x+y$ and the section $s(z)=(z,0)$ satisfy $qs=1$.
In the operational system with read and apply, both are structure-preserving morphisms, and the image of the idempotent $d(x,y)=(x+y,0)$ is isomorphic to the single ledger.
On the other hand, if one requires a section that also preserves compact under the same name, applying compact to $s(z)=(z,0)$ yields $(z-t,t)$, which leaves the image of $d$.
In such a case, one must formulate the problem as a change problem translating compact to the empty word.

## 15.3 Naturality with Changes

Not only for individual objects, organizing the relations among changes that preserve comparisons into a category yields a normalization functor compatible with natural idempotents and fixed diagrams.

**Construction 15.6 (Category of comparison-preserving changes).**
First, define the **category of comparisons** as follows:

- **Objects** are triples $(X,Y,c:X\to Y)$.
- **Morphisms** $(X,Y,c)\to(X',Y',c')$ are pairs of morphisms $(a:X\to X',b:Y\to Y')$ satisfying the commutativity equation $bc=c'a$.
- **Composition** is componentwise composition $(a'a,b'b)$; pasting commutative squares yields a morphism again.

Next, equip each object with idempotents $e:X\to X$ and $d:Y\to Y$ subject to the compatibility condition $dc=ce$, forming objects $(X,Y,c,e,d)$.
For morphisms $(a,b)$ here, in addition to comparison commutativity $bc=c'a$, we impose commutativity with the idempotents: $ae=e'a$ and $bd=d'b$.
Setting the normalized comparison to be $\bar c=dce=dc=ce$, the assignment

```math
\mathcal N:(X,Y,c,e,d)\longmapsto
\bigl((X,e),(Y,d),\bar c\bigr),\qquad
(a,b)\longmapsto(e'ae,d'bd)
```

defines a functor to the category of comparisons over the Karoubi envelope.
Indeed, $(d'bd)\bar c=d'bce=d'c'ae=\bar c'(e'ae)$ preserves comparison commutativity. In composition, intermediate idempotents can be commuted past morphisms and eliminated, and the identity pair $(1_X,1_Y)$ is sent to the Karoubi identity pair $(e,d)$.

Let us apply this to families of natural transformations. For a natural isomorphism $\alpha:D\Rightarrow V$ and a natural idempotent $d:V\Rightarrow V$, $e=\alpha^{-1}d\alpha$ is a natural idempotent on $D$, and the composite $d\alpha$ gives a natural isomorphism between functors valued in the Karoubi envelope.
Here naturality follows by combining the two commutativity equations $V(h)d_X=d_{X'}V(h)$ and $V(h)\alpha_X=\alpha_{X'}D(h)$.
Note that in order to treat sections chosen individually at each object as a natural section, one must verify the former commutativity equation $V(h)d_X=d_{X'}V(h)$ separately.

Placing this comparison along each edge of a fixed diagram from Chapter 8 preserves both commutative pairs of changes and fixed trivializations simultaneously.
When transporting evaluation conditions as well, one uses Theorem 14.10. The question of whether the original admissibility conditions can be recovered solely from the normalized conditions reduces to the problem of "reflection" treated in the next section.

## 15.4 Preservation, Reflection, and Lifts

The normalization functor $\mathcal N$ sends changes preserving comparison in the original category to changes preserving comparison in the image category (preservation).
Conversely, we precisely characterize whether a change preserving comparison on the image side also preserves comparison on the original side (reflection), and whether a change given on the image side lifts from the original side (lifting), in the framework of groups of invertible automorphisms.

**Definition 15.7 (Groups built from a concrete comparison).**
Fix an object $(X,Y,c,e,d)$ of Construction 15.6, and define the group $G$ of automorphisms commuting with the idempotents and the subgroup $\Gamma$ preserving the comparison $c$ by

```math
G=C_{\mathrm{Aut}(X)}(e)\times C_{\mathrm{Aut}(Y)}(d),\qquad
\Gamma=\{(a,b)\in G\mid bc=ca\}.
```

Here the centralizer conditions mean $ae=ea$ and $bd=db$.
Since $\Gamma$ is closed under composition of commutativity equations and taking inverses, it is a subgroup of $G$.

On the image side (in the Karoubi envelope), let $Q=\mathrm{Aut}_{\mathrm{Kar}}(X,e)\times\mathrm{Aut}_{\mathrm{Kar}}(Y,d)$ be the endpoint automorphism group, and let $\Delta$ be the subgroup preserving the normalized comparison $\bar c$.
Then the map

```math
r:G\longrightarrow Q,\qquad r(a,b)=(eae,dbd)
```

is a group homomorphism (indeed, $a^{-1}$ and $b^{-1}$ also commute with $e$ and $d$ respectively, giving the inverses on the image side).
Functoriality in Construction 15.6 implies $r(\Gamma)\subseteq\Delta$.
In this way, the pair of groups and compatible subgroups is constructed directly from actual endpoint changes and comparison equations.

The next theorem gives the reflection criterion for compatibility and the structure of the space of all lifts of a change on the image side.

**Theorem 15.8 (Reflection and all lifts).**
For any group homomorphism $r:G\to Q$ and subgroups $\Gamma\le G$, $\Delta\le Q$ satisfying $r(\Gamma)\subseteq\Delta$, the following are equivalent:

```math
r^{-1}(\Delta)=\Gamma
\quad\Longleftrightarrow\quad
\ker r\subseteq\Gamma\quad\text{and}\quad
r(\Gamma)=\Delta\cap\mathop{\mathrm{im}}r.
```

Moreover, for a specified $\delta\in\Delta$, a compatible lift exists if and only if $\delta\in r(\Gamma)$.
Fixing one lift $\gamma_0\in\Gamma$ and setting $L=\ker(r|_\Gamma)$ for the kernel of the restricted homomorphism, the set of all compatible lifts of $\delta$ is a right $L$-torsor:

```math
(r|_\Gamma)^{-1}(\delta)=\gamma_0L.
```

**Proof.**
First, we prove the equivalence in the first part. Assume the left-hand side $r^{-1}(\Delta)=\Gamma$. Then the preimage $\ker r$ of the identity element is certainly contained in $\Gamma$. Also, for any $\delta\in\Delta\cap\mathop{\mathrm{im}}r$, choosing $g\in G$ with $r(g)=\delta$, the assumption gives $g\in\Gamma$, hence $\delta\in r(\Gamma)$, proving the image equality.
Conversely, assume the right-hand side and let $g\in G$ satisfy $r(g)\in\Delta$. By the image equality, there exists $\gamma\in\Gamma$ with $r(\gamma)=r(g)$. Then $\gamma^{-1}g\in\ker r\subseteq\Gamma$, so $g=\gamma(\gamma^{-1}g)\in\Gamma$, which gives $r^{-1}(\Delta)=\Gamma$.

Next, we prove the second part. The existence condition $\delta\in r(\Gamma)$ for a lift is the very definition of the image.
For any two compatible lifts $\gamma_0,\gamma\in(r|_\Gamma)^{-1}(\delta)$, their difference $\gamma_0^{-1}\gamma$ lies in $L=\ker(r|_\Gamma)$, and conversely multiplying $\gamma_0$ on the right by any element of $L$ leaves its image under $r$ equal to $\delta$. Since this difference is uniquely determined by $\gamma$, the right action of $L$ is free and transitive, forming a right $L$-torsor. $\square$

The following two finite examples clearly distinguish failure of reflection (violation of the kernel condition) from non-liftability (deficiency of the image) as mutually independent phenomena.

**Example 15.9 (Incompatible changes invisible to observation).**
First, we examine an example where reflection fails. Let $X=Y=\{0,1,2\}$, $c=1$, and let the idempotent $e=d$ be the constant map sending every element to $0$ (with the identity operation and constant observation).
Since the transposition $\tau=(12)$ commutes with $d$, the pair $(\tau,1)$ belongs to $G$, and moreover $r(\tau,1)=(d,d)$, so it lies in $\ker r$.
However, $1\circ c\ne c\circ\tau$, so $(\tau,1)\notin\Gamma$.
Because the image is a single point and trivially preserves comparison, the reflection condition $r^{-1}(\Delta)=\Gamma$ fails.
On the other hand, the single identity change on the image side admits two compatible lifts, $(1,1)$ and $(\tau,\tau)$.

Next, on the same 3-element set, set $e(0)=0$ and $e(1)=e(2)=1$ (with $c=1$, $d=e$).
The identity comparison on the image set $\{0,1\}$ admits the automorphism swapping $0$ and $1$ simultaneously.
However, any bijection commuting with $e$ must map each fiber bijectively onto the corresponding fiber.
Since the fiber over $0$ has size $1$ while the fiber over $1$ has size $2$, this swap does not lift to the original set.
In this second example, the centralizer is trivial, so $G=\Gamma=1$, whereas $\Delta\cong\mathbb Z/2$.
Thus both the kernel condition $\ker r\subseteq\Gamma$ and the equality $r(\Gamma)=\Delta\cap\mathop{\mathrm{im}}r$ for reflection hold, yet $r|_\Gamma$ is not surjective.
In this way, failure of reflection of compatibility in the first example and non-liftability of a specified change in the second example are distinctly different phenomena.

## 15.5 All Lifts and Residual Freedom

Finally, we examine the extension obstruction measuring whether a group section (a lift preserving composition) exists when individual lifts exist for every element, and we formalize the totality of lifts—including non-invertible changes—as a 2-fiber.

When the homomorphism $r|_\Gamma:\Gamma\to\Delta$ is surjective, we obtain a short exact sequence

```math
1\longrightarrow L\longrightarrow\Gamma\longrightarrow\Delta\longrightarrow1.
```

Here, choosing one lift individually for each $\delta\in\Delta$ is in general different from choosing a group section preserving composition (a homomorphism $s:\Delta\to\Gamma$).
For any choice of lifts $s:\Delta\to\Gamma$ satisfying $s(1)=1$,

```math
a(\delta_2,\delta_1)=s(\delta_2)s(\delta_1)s(\delta_2\delta_1)^{-1}\in L
```

measures its deviation from preserving composition. Having $a(\delta_2,\delta_1)=1$ for all pairs $(\delta_2,\delta_1)$ is equivalent to $s$ being a group homomorphism.
For example, in the canonical surjection $\mathbb Z/4\to\mathbb Z/2$, any lift of the nonzero element is odd and therefore has order $4$, so no group section with an element of order $2$ exists.

Next, in order to retain non-invertible changes directly as objects, write $\mathcal N:\mathcal K\to\mathcal K'$ for the normalization functor of Construction 15.6, and construct its arrow category $\mathrm{Ar}(\mathcal K)$:

- **Objects** of $\mathrm{Ar}(\mathcal K)$ are arbitrary morphisms $h:X\to Y$ in $\mathcal K$ (regardless of invertibility).
- **Morphisms** $h\to h'$ are pairs $(a,b)$ satisfying the commutativity equation $b h=h'a$.

Even if we take the core $\mathrm{Ar}(\mathcal K)^\simeq$ retaining only invertible comparison morphisms from this arrow category, the change $h$ itself as an object is not required to be invertible.
The normalization functor $\mathcal N$ assigns $h\mapsto\mathcal N(h)$ on objects and $(a,b)\mapsto(\mathcal N(a),\mathcal N(b))$ on morphisms, defining a functor between cores

```math
\mathcal N^\to:\mathrm{Ar}(\mathcal K)^\simeq\longrightarrow\mathrm{Ar}(\mathcal K')^\simeq.
```

Since commutative squares and their compositions are transported by the functor, this assignment preserves objects, all comparison morphisms, identities, and compositions.

For a specified morphism $\delta$ on the observation (image) side, the **category of all lifts** is defined as the 2-fiber of this functor $\mathcal N^\to$:

- **Objects** are pairs $(h,\theta:\mathcal N^\to(h)\cong\delta)$, where $\theta$ is a commutative square consisting of two endpoint isomorphisms.
- **Comparison morphisms** are isomorphisms $\zeta:h\cong h'$ satisfying $\theta'\mathcal N^\to(\zeta)=\theta$ (this equation denotes componentwise equality at both endpoints).

This applies the same "core of the arrow category" construction as the groupoid of all changes in Chapter 7 directly to the category of comparisons and normalization.
Furthermore, fixed conditions and evaluation conditions can be added by the same 2-fiber and subfunctor construction as $\mathcal F^{\partial}_{a,H,V}$ in Chapter 8. The key point is that comparison morphisms are retained before collapsing to a mere set of objects.
For example, an idempotent map onto one element of a two-element set has no inverse and cannot be an element of the group $G$, yet it is handled seamlessly as an object in this fiber of all changes.

**Problem 15.10.**
For a specified semantic category and admissible rules $H$, present the fiber of non-invertible changes of Construction 15.6 from the expressions of primitive operations.
Determine separately the existence of image-side changes and the lifting of all comparison morphisms between them.

**Problem 15.11.**
For a non-exact equational theory interpretation of Construction 14.6b, determine the invertibility of the mate constructed in Theorem 15.2 from the Law presentation and operation translations.
In extensions including domains of partial operations, first construct the left adjoint in the relevant category.
Furthermore, determine the relationship between invertibility of the mate restricted to constrained solution families and its invertibility on the entire semantic category.

## 15.6 Information Loss of Isomorphic Comparisons and Endpoint Observation Kernels

For an isomorphic comparison, those changes invisible to observation that break the comparison can be classified by the observation kernel at the target endpoint alone.
Here we determine the set of changes having the same observation result, identified up to composition with compatible changes invisible to observation.

**Theorem 15.12 (Classification by endpoint observation kernels).**
Fix an observation functor $O:\mathcal E\to\mathcal B$ between categories and an isomorphism $c:X\xrightarrow{\sim}Y$.
In this section, set

```math
\begin{gathered}
G_X=\mathop{\mathrm{Aut}}\nolimits _{\mathcal E}(X),\qquad
G_Y=\mathop{\mathrm{Aut}}\nolimits _{\mathcal E}(Y),\qquad
T:G_X\xrightarrow{\sim}G_Y,\quad T(a)=cac^{-1},\\
r_X(a)=O(a),\qquad r_Y(b)=O(b),\qquad
K_X=\ker r_X,\quad K_Y=\ker r_Y,\\
G=G_X\times G_Y,\qquad r=r_X\times r_Y,\qquad
\Gamma=\{(a,b):bc=ca\},\qquad K=\ker r,\quad L=K\cap\Gamma.
\end{gathered}
```

Read $L$ as a subgroup of $K$. Then $T$ restricts to $K_X\xrightarrow{\sim}K_Y$, and

```math
K=K_X\times K_Y,\qquad
L=\{(a,T(a)):a\in K_X\}.
```

Letting $K/L$ be the set of left cosets $kL$ with basepoint $L$, the following is a basepoint-preserving bijection:

```math
\Psi:K/L\xrightarrow{\sim}K_Y,\qquad
\Psi([(a,b)])=bT(a)^{-1},\qquad
\Psi^{-1}(y)=[(1,y)].
```

Consequently, the information-loss set $K/L$ of changes invisible to observation is a singleton if and only if $K_Y=1$.

**Proof.**
By functoriality, $r_Y(T(a))=O(c)r_X(a)O(c)^{-1}$, and applying the same formula to $c^{-1}$ yields $T(K_X)=K_Y$.
The kernel of the product observation is the product of the kernels of both components, and the compatibility equation $bc=ca$ is equivalent to $b=T(a)$, giving the descriptions of $K$ and $L$.

Replacing a representative by $(a,b)(u,T(u))=(au,bT(u))$ gives

```math
bT(u)T(au)^{-1}
=bT(u)T(u)^{-1}T(a)^{-1}
=bT(a)^{-1}.
```

Thus $\Psi$ is well-defined on cosets. Conversely, $(a,b)(a^{-1},T(a^{-1}))=(1,bT(a)^{-1})$, and the right factor lies in $L$.
This identity together with $\Psi([(1,y)])=y$ shows that the two maps are mutually inverse. The basepoint maps to the identity element. $\square$

Normality of $L$ is not needed for the coset set used here.
For example, let $X=Y$ be a 3-point model whose only operation is the identity and whose observation is constant, let $c=1$, and let $O$ be the functor to the 1-point model.
In this case $K=S_3\times S_3$ and $L=\{(a,a):a\in S_3\}$.
Taking $u=(123)$ and $v=(12)$, we have $(u,1)(v,v)(u^{-1},1)=(uvu^{-1},v)\notin L$, so $L$ is not normal.
The theorem nevertheless identifies $K/L$ with $S_3$ as a 6-element pointed set.

For applying this to Definition 15.7, first take the category whose objects are pairs $(X,e)$ with an idempotent and whose morphisms are morphisms satisfying $ae=e'a$.
Take its observation functor to be $(X,e)\mapsto(X,e)\in\mathop{\mathrm{Kar}}\nolimits (\mathcal E)$, $a\mapsto e'ae$.
The identity morphism maps to $e$, and preservation of composition follows from commutativity with idempotents.
Since an isomorphic comparison $c$ satisfies $dc=ce$, it is an isomorphism in this category.
The endpoint automorphism groups are precisely the centralizers of Definition 15.7, so Theorem 15.12 applies to the actual kernel $K$ and compatible kernel $L$ of normalization.
The condition for judging compatibility from observation alone connects to the factorization in [Chapter 20](../ch20-observation-sufficiency/).

## 15.7 Components and Naturality of a Specified Normalization

The commutativity equation imposed for naturality in Construction 15.6 does not follow merely from having an idempotent on each object.
In the following example, we construct an admissible morphism from primitive declarations and compute its two composites with the specified component directly.

**Example 15.13 (Endpoint-dependent tag swap).**
Declare two sorts $V,A$ and unary operations $s,t:A\to V$, with no additional Laws.
Take state observations on both sorts to be constant maps to a 1-element set. Define a model $X$ by

```math
V_X=\{0,1\},\qquad A_X=\{0,1\}^2\times\mathbb F_2,\qquad
s(x,y,\epsilon)=x,\quad t(x,y,\epsilon)=y.
```

The first and second components are the endpoints of an operation, and the third component is a tag invisible to observation.
Define a specified normalization $d:X\to X$ and an invertible change $h:X\to X$ by

```math
\begin{array}{ll}
d_V(x)=0,&d_A(x,y,\epsilon)=(0,0,\epsilon),\\
h_V(x)=x,&h_A(x,y,\epsilon)=(x,y,\epsilon+x).
\end{array}
```

On the right-hand side, $x\in\{0,1\}$ is read as an element of $\mathbb F_2$.
For both morphisms, $s f_A=f_Vs$ and $t f_A=f_Vt$ hold, and the constant observations are preserved.
Hence both are actual semantic morphisms. Moreover, $d^2=d$ and $h^2=1$.
However, at $a=(1,1,0)\in A_X$, we have

```math
(h_A d_A)(a)=(0,0,0),\qquad
(d_A h_A)(a)=(0,0,1).
```

Define a functor $F$ from the one-object category with morphisms $\{1,h\}$ to the semantic category using this model and invertible change.
The specified component $d_X$ forms an idempotent family of components, yet $F(h)d_X=d_XF(h)$ fails at the element above, so it does not define a natural transformation $F\Rightarrow F$.
While the image isomorphism of Theorem 15.4 holds componentwise, obtaining a natural normalization as in Construction 15.6 from this family of components requires verifying commutativity separately for every admissible morphism.

Theorem 15.8 can also be applied to the actual group homomorphisms for all lifts constructed from the holonomy of Chapter 9.
This chapter has extended that classification to the general framework of comparisons and normalization. The following Chapter 16 connects this to kernels and cokernels of linear complex comparisons, and hands off observationally indistinguishable changes such as Example 15.9 to the observation sufficiency of Chapter 20. Moreover, to the reconstruction in Chapter 22, we pass on a sharp distinction among the three levels: comparison in the original category, comparison of images in the Karoubi envelope, and the fiber of all changes.
