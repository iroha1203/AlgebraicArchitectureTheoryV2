---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 4: Coefficient Realizations and Semantic Recovery — AAT Monograph"
heading: "Chapter 4: Coefficient Realizations and Semantic Recovery"
eyebrow: "Part II · Chapter 4"
abstract: "Constructs the copying and tensor realization schemes for introducing coefficients into AAT models, and compares their behavior on primitive operations, all morphisms, Laws, and base change to determine the extent to which native semantics is recovered."
description: "Chapter 4 of the AAT Monograph: coefficient realization schemes, copying coalgebras, support profiles for infinite carriers, tensor realizations of modules, and recovery of objects, morphisms, and Laws."
order: 106
llmsLabel: "AAT Ch. 4: Coefficient Realizations"
sourcePath: "docs/aat/algebraic_geometric_theory/part_2/chapter_4_coefficient_realizations.md"
---

When introducing coefficients into a model, one must specify explicitly what counts as a state and which maps are admitted as operations. The copying scheme, which retains the states of a set directly as a basis, and the tensor scheme, which extends scalars on modules, yield different families of realizations even when starting from the same native structure. In this chapter we construct both schemes, compare their behavior on primitive operations, all morphisms, Laws, and base change, and determine the extent to which the original semantics is recovered.

## 4.1 Primitive Realization Data and Functors Along Coefficients

We first fix our standing assumption on coefficient rings and set up the general framework of coefficient realizations for a primitive presentation. The base ring $k$ is a commutative ring with unity, and ring homomorphisms are required to preserve unity (the zero ring is included). Throughout, $U$ denotes a declaration context introduced in Chapter 3, as distinguished from an open subset of the coefficient space.

**Definition 4.1 (Coefficient realization scheme).**
A realization scheme $\sigma$ for a primitive presentation $\mathcal P|_U$ consists of specifying the following four construction rules:

1. **Admissible carriers and correspondence rules**: For each $k$-algebra $R$, specify the class of admissible carriers and maps between them, together with the rule constructing them from native carriers. Carriers may be modules, coalgebras, sheaves on schemes, and the like. The correspondence between elements or designated points of carriers and the typed Atoms of Chapter 1 is also included here.
2. **Construction rules for primitive structure**: Provide the formulas constructing total operations, subobjects representing relations, domains of partial operations and maps on them, and values of quantities. Specify as well the structure that morphisms are required to preserve.
3. **Base-change rules**: For each ring homomorphism $\alpha:R\to R'$, specify the formulas transforming carriers and primitive maps, together with the map sending native inputs.
4. **Law interpretation rules**: Specify the rule for interpreting Law formulas on the carriers, stating explicitly whether satisfaction is evaluated in sets, locally on sheaves, or as equalities of tensor maps.

From these data, we write $\mathcal A_{\mathbb T,\sigma}(U,R)$ for the category whose objects are admissible carriers equipped with primitive operations satisfying all required Laws, and whose morphisms are all maps satisfying the preservation conditions of [Equation (2.1)](../ch02-models-and-morphisms/). When a relation is represented by a subobject, a morphism preserves the relation if it factors through that subobject. That identities and composites of morphisms satisfy the preservation conditions follows from composing the same commutative diagrams as in Chapter 2.

This determines a semantic category for each coefficient ring $R$. Moreover, for any scheme for which one can prove that base change preserves objects, morphisms, and Laws, and that the unit and associativity comparison isomorphisms are coherent, one obtains a pseudofunctor on the category of coefficient rings. The classes of objects for the two schemes used in Part II are defined as follows:

- **Copying scheme**: One admits sheaf structures on the coefficient scheme $\mathrm{Spec}\,R$ that, over a Zariski open cover of $\mathrm{Spec}\,R$, are isomorphic as whole structures to constant realizations of native models. Not only the locally constant carriers, but also the operations, relations, and domains are matched over the same cover with those of the native structures. Morphisms are all sheaf morphisms preserving this structure. We call such an object a **Zariski locally split copying realization**. One may choose a different native model $A_i$ on each piece of the cover; it is not required to use the same model on different pieces. A constant realization obtained by choosing a single native model globally is included as the case of the trivial cover.
- **Tensor scheme**: One admits arbitrary $R$-modules as the carriers of each sort, and considers structures equipped with finite-arity multilinear operations and designated elements. Required Laws are equalities of tensor expressions having the same input and output types (the syntax of tensor expressions and their base change are treated in Construction 4.8 and Proposition 4.10). Morphisms are all structure-preserving linear maps. When relations or partial operations are adjoined, their domains are specified separately in Construction 4.8.

Sheaves in the copying scheme are tested on schemes over $\mathrm{Spec}\,R$ and interpreted using Zariski open covers. On sheaves, equalities and relations are read as subsheaves, conjunction as intersection of subsheaves, disjunction as union of subsheaves, and existential quantification as the image subsheaf under projection. Thus disjunctions and existential quantifications need only hold locally. Satisfaction of a Law $\iota\vdash\chi$ is defined as the inclusion between the two interpreted subsheaves. This is the natural extension of the set-theoretic interpretation of Chapter 1 to sheaves, and is distinct from evaluating disjunctions or existential quantifications directly on the set of global sections. The relation between the two in the copying scheme is computed in Section 4.5.

Hereafter, a structure given on sets or modules prior to introducing coefficients is called a **native structure**. Rather than assuming from the outset that a general family of realizations forms a single scheme, we begin by constructing the carriers and maps directly.

## 4.2 Coalgebras Preserving Copying and Discarding

In operations and Laws on sets, it occurs naturally that the same variable is referenced multiple times or that part of the input is discarded. To represent these faithfully over a coefficient ring, we construct coalgebras equipped with copying and discarding structure, together with the corresponding constant schemes.

**Construction 4.2 (Copying and families of states).**
For any set $X$ and commutative ring $R$, define the free $R$-module, comultiplication $\Delta$, counit $\epsilon$, and $R$-scheme $\underline X_R$ by

```math
C_R(X)=\bigoplus_{x\in X}Re_x,\qquad
\Delta(e_x)=e_x\otimes e_x,\qquad \epsilon(e_x)=1,
\qquad \underline X_R=\coprod_{x\in X}\mathrm{Spec}\,R
```

Coassociativity and cocommutativity of $\Delta$ and the counit law for $\epsilon$ follow immediately by evaluating both sides on each basis element $e_x$. A map of sets $f:X\to Y$ induces the coalgebra morphism determined by $e_x\mapsto e_{f(x)}$ and the scheme morphism sending component $x$ to component $f(x)$. We identify $C_R(X\times Y)=C_R(X)\otimes_R C_R(Y)$ via the isomorphism sending the basis element $e_{(x,y)}$ to $e_x\otimes e_y$, with the empty product equal to $R$. In this setting, repetition of a variable is carried by the comultiplication $\Delta$, and discarding of a variable is carried by the counit $\epsilon$.

The next theorem shows that all morphisms between these coalgebra representations, as well as all morphisms between the corresponding constant schemes, are completely described by finite partitions into orthogonal idempotents.

**Theorem 4.3 (All morphisms of copying representations).**
For any sets $X,Y$ and any commutative ring $R$, there is a natural bijection

```math
\mathrm{Coalg}_R(C_R(X),C_R(Y))
\ \cong\
\mathrm{Hom}_{R\text{-}\mathrm{Sch}}(\underline X_R,\underline Y_R)
```

Both sides are moreover in bijection with the set of families of coefficients $(a_{xy})_{y\in Y}$ having finite support for each $x\in X$ and satisfying

**Equation (4.1)**

```math
a_{xy}^2=a_{xy},\qquad a_{xy}a_{xz}=0\ (y\ne z),\qquad
\sum_y a_{xy}=1
```

In particular, if $R\ne 0$ and the only idempotents of $R$ are $0$ and $1$, then this $\mathrm{Hom}$-set is in bijection with the set $\mathrm{Set}(X,Y)$ of all maps of sets.

**Proof.**
We first establish the correspondence between coalgebra morphisms and Equation (4.1). An $R$-linear map $f:C_R(X)\to C_R(Y)$ is uniquely determined by the images of the basis elements $e_x\mapsto\sum_y a_{xy}e_y$, and since each image lies in the direct sum, each row $(a_{xy})_{y\in Y}$ has finite support. Comparing the $e_y\otimes e_z$-components of both sides of the comultiplication preservation condition $\Delta f(e_x)=(f\otimes f)\Delta(e_x)$, the diagonal terms $y=z$ yield idempotency $a_{xy}^2=a_{xy}$ and the off-diagonal terms $y\ne z$ yield orthogonality $a_{xy}a_{xz}=0$. The counit preservation condition $\epsilon f(e_x)=\epsilon(e_x)$ is precisely the sum-to-$1$ condition $\sum_y a_{xy}=1$. Conversely, for any family of coefficients satisfying Equation (4.1), these two preservation equations hold on every basis element.

Next we establish the correspondence between scheme morphisms and Equation (4.1). Restricting an $R$-scheme morphism $\underline X_R\to\underline Y_R$ to the copy of $\mathrm{Spec}\,R$ indexed by each input component $x$, the preimages of the output components $y$ form pairwise disjoint clopen subsets covering $\mathrm{Spec}\,R$. By quasi-compactness of an affine scheme, only finitely many of these preimages are nonempty. By [Lemma B.1](../appendix-b-coefficients-and-descent/), which gives the correspondence between clopen subsets and idempotents, each preimage is the basic open set $D(a_{xy})$ for a unique idempotent $a_{xy}$, and $(a_{xy})_{y\in Y}$ satisfies Equation (4.1). On each $D(a_{xy})$, the only $R$-morphism to the output component $\mathrm{Spec}\,R$ is the structure morphism. Conversely, gluing the structure morphisms along the clopen partition determined by Equation (4.1) produces a scheme morphism. These two constructions are mutually inverse.

Finally, we verify naturality and the special case. Base change along a ring homomorphism $\alpha:R\to R'$ sends $a_{xy}\mapsto\alpha(a_{xy})$, which agrees with pulling back the clopen partition. Composition of morphisms refines the clopen partitions over the intermediate component, yielding coefficients $\sum_y a_{xy}b_{yz}$. Thus the bijections above preserve identities, composition, and base change. When $R\ne 0$ and the only idempotents are $0,1$, each row $x$ has a unique entry equal to $1$, and its index $y$ gives the value $f(x)$ of the map. □

Extreme cases also fit directly into Equation (4.1). When $X=\varnothing$, both sides have a unique morphism. When $Y=\varnothing$, $X\ne\varnothing$, and $R\ne 0$, the sum-to-$1$ condition cannot be satisfied, so no morphism exists. Over the zero ring $R=0$, every $C_R(X)$ is the zero module and every $\underline X_R$ is the empty scheme, so the set of morphisms is a singleton.

**Example 4.4 (Boolean conjunction and repeated variables).**
Consider the linearization $m(e_a\otimes e_b)=e_{a\wedge b}$ of conjunction on $B=\{0,1\}$. On each basis element we have $m\Delta(e_a)=e_a$, so factoring through comultiplication gives $m\Delta=\mathrm{id}$. On the other hand, taking the direct tensor square of $v=u e_0+w e_1$ yields $m(v\otimes v)=(u^2+2uw)e_0+w^2e_1$. For instance, over $R=\mathbb Z$ with $v=2e_1$, we have $m(v\otimes v)=4e_1\ne 2e_1$, so idempotency fails. Repetition of a variable in a native Law is carried by the copying morphism $\Delta(v)=u e_0\otimes e_0+w e_1\otimes e_1$, not by the direct tensor product.

## 4.3 Infinite Carriers and Totality

When the carriers $X,Y$ are infinite sets, there is in general no finite set of candidate outputs common to all inputs $x\in X$. Nevertheless, by Theorem 4.3, the support of each individual row is always finite. In this section we introduce profiles specifying a finite set of candidate outputs for each row, and describe all morphisms between infinite carriers and their composition as a directed system of affine schemes.

**Definition 4.5 (Support profile).**
A **support profile** $F$ for sets $X,Y$ is a family assigning to each $x\in X$ a finite subset $F_x\subseteq Y$ (the empty set is allowed). For a support profile $F$, define the affine scheme $P_F$ by

```math
P_F=\mathrm{Spec}\,
k[a_{xy}\mid x\in X,\ y\in F_x]/
\left(a_{xy}^2-a_{xy},\ a_{xy}a_{xz}\ (y\ne z),\
       \sum_{y\in F_x}a_{xy}-1\right).
```

Here each row sum is a finite sum, while the total number of variables and relations may be any small set. If $F_x\subseteq F'_x$ for every $x\in X$, setting the newly added coefficients to $0$ defines a closed immersion $P_F\to P_{F'}$. Since taking the union of two support profiles row by row still yields finite subsets, the indexing set of all support profiles is directed.

**Theorem 4.6 (Recovery and composition via all support profiles).**
For any $k$-algebra $R$, there is a natural bijection

```math
\mathop{\mathrm{colim}}_F P_F(R)
\ \cong\ \mathrm{Coalg}_R(C_R(X),C_R(Y))
```

Moreover, if $F$ is a support profile for $f:X\rightsquigarrow Y$ and $H$ is a support profile for $g:Y\rightsquigarrow Z$, then composition is given by

**Equation (4.2)**

```math
K_x=\bigcup_{y\in F_x}H_y,\qquad
c_{xz}=\sum_{y\in F_x}a_{xy}b_{yz}\quad(z\in K_x)
```

(with coefficients outside the index range understood as $0$). This defines a morphism of schemes $P_F\times_k P_H\to P_K$ that is compatible with enlarging support profiles, identities, triple composition, and base change.

**Proof.**
We first prove the bijection with the colimit. By Theorem 4.3, every row of any coalgebra morphism has finite support, so one can choose a support profile $F$ covering it. If two presentations represent the same morphism, passing to the row-wise union and padding missing entries with $0$ makes the two coefficient families equal. Hence the map from the colimit is bijective.

Next we check compatibility of composition. In Equation (4.2), since $F_x$ and each $H_y$ are finite, $K_x$ is also finite. Expanding the product $c_{xz}c_{xw}$, cross terms with $y\ne y'$ vanish because $a_{xy}a_{xy'}=0$. The remaining terms with $y=y'$ vanish when $z\ne w$ because $b_{yz}b_{yw}=0$, and equal $a_{xy}^2 b_{yz}^2 = a_{xy}b_{yz}$ when $z=w$; hence $c_{xz}^2=c_{xz}$ and $c_{xz}c_{xw}=0$ ($z\ne w$). For the sum, $\sum_z c_{xz}=\sum_y a_{xy}\sum_z b_{yz}=1$. Thus $(c_{xz})$ satisfies Equation (4.1), and Equation (4.2), being given by polynomials of finite sums, defines a scheme morphism $P_F\times_k P_H\to P_K$. Padding with zeros does not change the values of finite sums; the identity is given by $F_x=\{x\},\ a_{xx}=1$; and associativity follows from interchanging the order of finite double sums. Since ring homomorphisms preserve finite sums and products, composition is also compatible with base change. □

Here the colimit is constructed first as a set-valued functor on affine test rings. When used over general schemes, one glues the local families given by this functor. We do not assume that a single support profile can represent every local family over an arbitrary test scheme.

**Example 4.7 (Totality with infinite outputs).**
The identity map on $X=Y=\mathbb N$ is represented by the support profile $F_n=\{n\}$. In this example there is no finite output set common to all inputs. On the other hand, if one imposed only per-output idempotency and orthogonality, then a row with all coefficients equal to $0$ would also be permitted: any finite collection of idempotency and orthogonality equations holds on that zero row, whereas the sum-to-$1$ condition fails. Only when the finite support of each row is combined with the sum-to-$1$ condition does one obtain the condition selecting a total output.

## 4.4 Tensor Realizations of Modules and Comparison

We next construct the tensor scheme for modules and multilinear operations. We first specify the base-change rule, then give the natural comparison map with the copying scheme, and finally characterize when an equational Law holding on the native modules extends to all coefficient rings.

**Construction 4.8 (Base change by tensoring).**
For each sort $s$ give a $k$-module $M_s$, and give finite-arity $k$-multilinear operations $\mu_e:\bigotimes_i M_{s_i}\to M_t$ (a $0$-ary operation is a map $k\to M_t$, i.e., a designated element). For a coefficient ring $R$, set $M_{s,R}=M_s\otimes_k R$, and define the extended operation by extending multilinearly from

**Equation (4.3)**

```math
\mu_{e,R}(m_1\otimes r_1,\ldots,m_d\otimes r_d)
 =\mu_e(m_1,\ldots,m_d)\otimes\prod_i r_i
```

By the defining relations of the tensor product, this formula is independent of the choice of representatives. The carrier of the scalar sort is $R$, with its module structure providing addition and scalar action. Along a ring homomorphism $\alpha:R\to R'$, base change is given by $m\otimes r\mapsto m\otimes\alpha(r)$, and the same rule $E_s\mapsto E_s\otimes_R R'$ applies to any $R$-module realization. The unit isomorphism $M\otimes_k k\cong M$ and associativity isomorphism $(M\otimes_k R)\otimes_R R'\cong M\otimes_k R'$ are given by $(m\otimes r)\otimes r'\mapsto m\otimes\alpha(r)r'$, which are coherent across three-step base changes since both sides yield the same product on pure tensors.

Linear or multilinear quantities extend by the same rule as Equation (4.3). When relations or partial operations are added, their domains must be constructed separately. For example, suppose we are given a designated submodule $D\hookrightarrow\bigotimes_i M_{s_i}$ of the input tensor product and a linear map $p:D\to M_t$ such that this inclusion remains injective under every base change. Then we take membership of the pure tensor of the extended input tuple in $D\otimes_k R$ as the domain condition, and evaluate $p\otimes 1$ there. Splitting of the original inclusion is a sufficient condition for preserving injectivity under all base changes. Note that we do not automatically determine the domain of a tensor realization for an arbitrary subset from this example.

When both the copying scheme and the tensor scheme are applied to the same $k$-module, the two are compared by the following natural map.

**Theorem 4.9 (Natural comparison of the two schemes).**
For any $k$-module $M$ and any $k$-algebra $R$, there is a well-defined map

**Equation (4.4)**

```math
\iota_{M,R}:\underline{|M|}_k(R)\longrightarrow M\otimes_k R,
\qquad (a_m)_{m\in M}\longmapsto\sum_m m\otimes a_m
```

(where the sum on the right is finite). This map is natural in ring homomorphisms $R\to R'$, sends each constant point $m$ of the native structure to $m\otimes 1$, and commutes with addition, scalar action, and the designated linear and multilinear operations. For the scalar sort, the comparison is given by $\iota_{k,R}:\underline{|k|}_k(R)\to R$.

**Proof.**
Applying Theorem 4.3 to morphisms from a point, an element of the domain $\underline{|M|}_k(R)$ is a finite partition $(a_m)_{m\in M}$ satisfying Equation (4.1). Adding zero coefficients does not change the finite sum, and applying a ring homomorphism preserves the value of the finite sum, so the map is well-defined and natural under base change. The constant point $m$ corresponds to the partition with $a_m=1$ and all other entries $0$, so it is sent to $m\otimes 1$.

For partitions $(a_{i,m})$ of the inputs $i=1,\ldots,d$, take the products $\prod_i a_{i,m_i}$ to form their common refinement. The output of the copied operation $\mu_e$ is the partition selecting the value $\mu_e(m_1,\ldots,m_d)$ on this common refinement. Its image under Equation (4.4) is

```math
\sum_{m_1,\ldots,m_d}
 \mu_e(m_1,\ldots,m_d)\otimes\prod_i a_{i,m_i}
 =\mu_{e,R}\left(\sum_m m\otimes a_{1,m},\ldots,
                  \sum_m m\otimes a_{d,m}\right)
```

which establishes commutativity with multilinear operations. For addition, selecting $m+n$ on the common refinement and using the fact that the other family of coefficients sums to $1$ splits the sum into the sum of the two images. Scalar action follows by the same calculation. Moreover, when the same input appears repeatedly, orthogonality $a_m a_{m'}=0$ ($m\ne m'$) eliminates cross terms between distinct pieces of the partition, so the same commutativity holds. □

Unlike in the copying scheme, an equational Law holding on the native modules does not automatically extend to all coefficient rings in the tensor scheme. The next proposition characterizes extendability via universal inputs.

**Proposition 4.10 (Condition for Laws to extend in the tensor scheme).**
Let $t,t'$ be two finite terms of output sort $u$ built from total multilinear operations. Then the condition that for every finite family of native module elements $m_{ij}\in M_{s_i}$ and formal variables $z_{ij}$,

**Equation (4.5)**

```math
t\left(\sum_j m_{1j}\otimes z_{1j},\ldots,\sum_j m_{dj}\otimes z_{dj}\right)
-t'\left(\sum_j m_{1j}\otimes z_{1j},\ldots,\sum_j m_{dj}\otimes z_{dj}\right)
=0
\quad\text{in }M_u\otimes_k k[z_{ij}]
```

holds is equivalent to the extended equation holding for all $k$-algebras $R$ and all inputs. Furthermore, if two tensor maps of the same type built from identities, permutations, primitive operations, tensor products, composition, finite sums, and scalar multiples are equal on the native modules, then they remain equal after any base change.

**Proof.**
We first prove the first statement. In any $k$-algebra $R$, an element of $M_{s_i}\otimes_k R$ can be written as a finite sum $\sum_j m_{ij}\otimes r_{ij}$. Substituting $z_{ij}\mapsto r_{ij}$ into Equation (4.5) yields equality for all $R$ and all inputs, giving sufficiency. Necessity follows immediately by taking $R=k[z_{ij}]$ and its formal inputs.

We next prove the second statement. Tensoring two tensor maps that are equal on the native modules directly with $R$ preserves equality, and one verifies by structural induction that each syntactic constructor (identity, permutation, primitive operation, tensor product, composition, finite sum, scalar multiple) commutes with base change as given by Equation (4.3). Multilinear identities defined on a common input tensor product fall under this second case by extending equality on pure tensors multilinearly. By contrast, for terms that omit inputs or have different degrees in different variables, one uses the universal-input criterion of the first statement. □

**Example 4.11 (Pointwise equations and infinitesimal directions).**
Viewing $k=\mathbb F_p$ as a ring structure, every element of the native ring $k$ satisfies the equation $x^p=x$. However, for the element $t$ of the polynomial ring $R=k[t]$, we have $t^p-t\ne 0$, so Equation (4.5) fails. Over the ring of dual numbers $R=k[\varepsilon]/(\varepsilon^2)$, we likewise have $\varepsilon^p=0\ne\varepsilon$. By contrast, a point over this $R$ of the copied state of the field $k$ merely selects a single element of the native field: indeed, the condition for $a+b\varepsilon$ to be idempotent is $a^2=a$ and $(2a-1)b=0$, and for either $a=0$ or $a=1$, $2a-1=\pm 1$ is invertible, forcing $b=0$. Hence the state $\varepsilon$ of the tensor realization $k\otimes_k R=R$ does not lie in the image of the comparison map of Theorem 4.9.

## 4.5 Recovery of Objects, All Morphisms, and Laws

In this section we examine the recovery of native structures, morphisms, and Laws, as well as Zariski descent, in the copying scheme; we also summarize how Atoms and quantities are read and state the recovery result for the tensor scheme.

**Theorem 4.12 (Recovery of copying realizations with primitive structure).**
Let $\mathbb T$ be any small theory from Chapter 1 and $A$ a native structure of its signature (if fixed sorts or designated values are used, fix those data in advance as well). Send the carrier $X_s(A)$ of each sort to $\underline{X_s(A)}_R$, each total operation to the morphism of Construction 4.2, each relation and partial-operation domain to $\underline{r_A}_R$ and $\underline{D_p^A}_R$ respectively, and each partial operation to the morphism on its domain. Interpret positive formulas by the sheaf rules of Section 4.1. Then the resulting copying realization satisfies:

1. The domain and value graph of every term, and the interpretation of every positive formula, are the constant subsheaves obtained by underlining the corresponding subsets in the native structure. Every Law holding in the native structure holds over every $k$-algebra $R$.
2. If $R$ is connected and nonzero, then all structure-preserving morphisms between two realizations obtained by this construction are in bijection with all structure-preserving morphisms between the native structures. Identities on fixed sorts, designated values, and preservation of quantities are also recovered.
3. Under the hypothesis of (2) ($R$ connected and nonzero), the full subcategory of $\mathcal A_{\mathbb T,\mathrm{copy}}(U,R)$ consisting of globally split objects isomorphic to constant realizations of native structures is equivalent to the native semantic category.
4. Base change commutes with primitive structure, identities and composition of morphisms, and declaration restriction.

**Proof.**
First we prove (1). The components (summands) of a finite product are indexed by tuples of inputs from the native structure. Since the domain and graph of each partial operation are the direct sums of the corresponding components, structural induction on term evaluation shows that the defined components and their outputs agree with those of the native structure. For positive formulas, equality selects the components where the outputs coincide, and a relation selects the designated components; conjunction gives intersection, disjunction gives union, and existential quantification gives the image of projection onto components possessing a witness. Hence the interpretation of any positive formula coincides with the constant subsheaf obtained by underlining its satisfaction set in the native structure. Since satisfaction of a Law is inclusion of two subsheaves, every Law holding in the native structure is preserved over every $R$.

Next we prove (2). Since $R$ is connected and nonzero, its only idempotents are $0$ and $1$. Applying Theorem 4.3 to each sort yields a unique family of set maps $h_s$ from any structure-preserving morphism. Reading the commutative diagram for a total operation on each input component yields precisely the first equation of Equation (2.1). Factoring through the subscheme of a relation is equivalent to the image of every native tuple in the relation lying in the target relation, and the same argument applies to domains and partial operations on them. Because $R\ne 0$, each input component $\mathrm{Spec}\,R$ is nonempty, so inclusions of components are also reflected backwards. This constructs correspondences in both directions and yields a bijection between all morphisms.

Next we prove (3). The structure of an object can be read back from its carriers, the graphs of all operations, the relations, and the domains. Since $R\ne 0$, no input component of the native structure is empty, so satisfaction of Laws expressed as inclusions of subsheaves is reflected back to the native structure. Thus the objects of the full subcategory in (3) are precisely those isomorphic to realizations of native models, which together with full faithfulness from (2) gives an equivalence of categories.

Finally we prove (4). Base change pulls back coefficients and declaration restriction forgets part of the declarations; these commute directly in the construction formulas above. □

**Example of local satisfaction.**
On the set $\{0,1\}$ with two constants $0,1$, the Law $\top\vdash_x(x=0\vee x=1)$ holds. For a nonzero ring $k$, a copying point over $R=k\times k$ may choose different values on the two factors. Globally this point is neither the constant $0$ nor the constant $1$, yet on the two clopen components covering $\mathrm{Spec}\,R$, one or the other disjunct holds. Law preservation in Theorem 4.12 uses this local interpretation of disjunction. Upon recovering the native set over a connected nonzero coefficient ring, one returns to the set-theoretic satisfaction of Chapter 1.

**Base change and descent of locally split objects.**
Over a Zariski open cover that splits a copying object of Definition 4.1, each carrier is represented by a constant scheme. Gluing these via the isomorphisms on overlaps shows that a locally split carrier is itself represented by a scheme, and the subschemes for relations and domains as well as the operation morphisms glue over the same cover. Under any base change, all of these data are pulled back via fiber product. The splitting open cover pulls back simultaneously, and since Laws are preserved locally by the computation in Theorem 4.12, they are preserved globally. The preservation conditions for morphisms are likewise preserved under pullback. Moreover, the unit and associativity isomorphisms furnished by the universal property of fiber products are coherent because all projections agree.

Next consider a family of locally split structures and cocycles given over a Zariski cover. Refining the cover by open covers that split the structure on each piece and gluing open subschemes as above yields global carriers, operations, and subobjects. Laws descend because they are local inclusions of subsheaves. Compatible families of local morphisms glue uniquely as morphisms of sheaves on each carrier, and the structure-preservation conditions can be checked locally. This proves Zariski descent for this class of objects and all its morphisms. The behavior of fppf descent for the same class of objects is treated separately in Problem 6.11.

**Reading Atoms and quantities.**
In the copying scheme, a state Atom $a:s$ corresponds to the basis element $e_a$ and the designated point of component $a$; an operation Atom corresponds to the structure map connecting those points; and a relation or domain Atom corresponds to the membership condition in the designated subobject. If value sorts are also realized by the copying scheme, then values—including opaque values whose internal structure is not inspected—are recovered verbatim by Theorem 4.12. On the other hand, when reading a native quantity $q:X\to k$ as a scalar in the coefficient ring $R$, one composes $\underline X_R\to\underline{|k|}_R$ with the comparison map of Theorem 4.9, obtaining the value $\sum_x a_x q(x)$ at a partition point $(a_x)$. This scalar reading is an additional map on top of the construction that preserves the value sort itself by copying. For example, the ring homomorphism $\mathbb Z\to\mathbb F_p$ sends distinct native values to the same scalar. One must therefore distinguish clearly between a fixed value sort in the recovery of all morphisms and the target of this scalar reading.

Finally, we summarize the recovery of objects and linear morphisms for the tensor scheme.

**Proposition 4.13 (Objects and all linear morphisms of tensor realizations).**
Reading an object obtained by Construction 4.8 at $R=k$ recovers the native modules and operations via the unit isomorphism. Moreover, for realizations $M,N$ constructed from two native modules, families of $R$-linear structure-preserving morphisms $h_R:M_R\to N_R$ natural in all $k$-algebras $R$ are in bijection with all structure-preserving linear morphisms between the native modules. Furthermore, for any fixed $R$, the morphisms in the coefficient semantic category are all structure-preserving $R$-linear morphisms over $R$.

**Proof.**
That the unit isomorphism $M\otimes_k k\cong M$ commutes with primitive operations follows directly from Construction 4.8. From a native structure-preserving linear morphism $h:M\to N$, one forms a natural family via $h\otimes 1$, and preservation of operations can be checked on pure tensors. Conversely, given a natural family $(h_R)$, taking its component $h_k$ at $R=k$ and using naturality with respect to the unit map $k\to R$ together with $R$-linearity gives

```math
h_R(m\otimes r)=r\,h_R(m\otimes 1)=h_k(m)\otimes r
```

so the entire family is uniquely determined by $h_k$. This correspondence is compatible with identities and composition. For a fixed $R$, the preservation conditions for a morphism are precisely additivity, scalar linearity, and commutativity with the primitive operations. □

This proposition distinguishes between a family of morphisms natural over all coefficients and a morphism existing individually over a single coefficient ring $R$. For instance, over the dual numbers $R=k[\varepsilon]/(\varepsilon^2)$, the map $R\to R,\ z\mapsto\varepsilon z$ is a linear morphism, but it cannot be obtained by choosing a single morphism over the field $k$ and applying base change. When constructing the family of all changes in Chapter 7, we include such morphisms appearing over individual coefficient rings as well.

In summary, the copying scheme transports any positive Law of any native structure onto sheaves, whereas the tensor scheme uses identities satisfying Proposition 4.10 or Laws verified separately together with their primitive domains. In Chapter 5 we vary quantities independently while keeping the state structure fixed, and in Chapter 6 we vary the finite locally free tensor realizations themselves.

[Part II](../) · [Notation](../notation/) ·
[Next chapter: Relative Geometry Arising from Quantities and Laws](../ch05-quantities-and-law-geometry/)
