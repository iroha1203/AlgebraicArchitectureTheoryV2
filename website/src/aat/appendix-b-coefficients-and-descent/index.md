---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Appendix B: Coefficients, Affine Constructions, and Descent — AAT Monograph"
heading: "Appendix B: Coefficients, Affine Constructions, and Descent"
eyebrow: "Appendix B"
abstract: "Establishes the algebraic and descent foundations used in Part II: clopen-idempotent correspondence, polynomial and symmetric algebras on arbitrary sets, base change of equations, faithfully flat descent for modules and finite locally free structures, gluing of open charts, and relative Spec over schemes and fppf stacks."
description: "Appendix B of the AAT Monograph: clopen partitions and idempotents, universal properties of polynomial and symmetric algebras, faithfully flat descent, chart gluing, and relative Spec."
order: 117
llmsLabel: "AAT Appendix B: Coefficients and Descent"
sourcePath: "docs/aat/algebraic_geometric_theory/appendix_b_coefficients_and_descent.md"
---

This appendix collects the algebraic constructions and the foundations of descent for assembling global objects from local data used in Part II (Chapters 4–6). For the $\mathrm{Spec}$ of a ring, we use the Zariski topology on prime ideals and the structure sheaf defined by localization. A quasi-coherent module is a sheaf of modules that on each affine open subset $\mathrm{Spec}\,R$ is isomorphic to the sheaf $\widetilde N$ associated to an $R$-module $N$, with $\widetilde N(D(f))=N_f$ on basic open subsets. These localizations satisfy the sheaf identity and gluing axioms by clearing denominators.

Quasi-coherence is equivalent to being of the form $\widetilde N$ over some affine open cover. Indeed, covering any affine open subset by a finite principal open cover subordinate to that cover and taking compatible sections of the localized modules yields a module whose localizations recover the modules on each piece. Consequently, a sheaf obtained by gluing local quasi-coherent modules via Lemma B.6 satisfies the definition above on every affine open subset as well.

## B.1 Coefficients and Affine Constructions

We first prove the correspondence between clopen partitions and idempotents used in the copying scheme of Chapter 4, the universal properties of polynomial rings, symmetric algebras, and $\mathrm{Spec}$ used to represent quantity models in Chapter 5, and the commutation of base change used in the relative geometry of Chapter 6.

**Lemma B.1 (Clopen partitions and idempotents).**
For a commutative ring $R$, idempotents $e$ of $R$ are in one-to-one correspondence with clopen subsets of $\mathrm{Spec}\,R$ via $e\mapsto D(e)$. Moreover, finite partitions of $\mathrm{Spec}\,R$ into pairwise disjoint clopen subsets are in one-to-one correspondence with finite families of pairwise orthogonal idempotents summing to $1$.

**Proof.**
If $e$ is idempotent, then $e(1-e)=0$ and $e+(1-e)=1$, so every prime ideal contains exactly one of $e$ and $1-e$; hence the complement of $D(e)$ is the open subset $D(1-e)$, showing that $D(e)$ is clopen.

Conversely, given a clopen subset $W\subseteq\mathrm{Spec}\,R$, gluing the constant section $1$ on $W$ with the constant section $0$ on its complement yields a global section $e\in R=\Gamma(\mathrm{Spec}\,R,\mathcal O)$. Since $e^2-e$ vanishes in every local ring, $e^2=e$, and $D(e)=W$. Two idempotents defining the same clopen subset $W$ take the same value ($0$ or $1$) in every local ring and are therefore equal. For a finite pairwise disjoint clopen partition, the products of distinct corresponding idempotents vanish locally and their sum is locally $1$, so orthogonality and sum-to-$1$ hold globally; the converse is verified similarly by reading values at each prime ideal. □

**Lemma B.2 (Polynomials, symmetric algebras, and Spec on arbitrary sets).**
For any small set $L$, the polynomial ring $k[t_l\mid l\in L]$ can be constructed as the free $k$-module with basis the monomials indexed by exponent functions $\nu:L\to\mathbb N$ of finite support. Defining multiplication by addition of exponents yields, for every $k$-algebra $R$, a natural bijection

```math
\mathrm{Hom}_{k\text{-}\mathrm{Alg}}(k[t_l],R)\cong R^L
```

Likewise, for any $k$-module $Q$, the commutative tensor algebra (symmetric algebra) $\mathrm{Sym}_k Q$ satisfies a natural bijection

```math
\mathrm{Hom}_{k\text{-}\mathrm{Alg}}(\mathrm{Sym}_k Q,R)
 \cong\mathrm{Hom}_k(Q,R)
```

Furthermore, for any $k$-scheme $T$ and any commutative $k$-algebra $B$, there is a natural bijection

```math
\mathrm{Hom}_k(T,\mathrm{Spec}\,B)
 \cong\mathrm{Hom}_{k\text{-}\mathrm{Alg}}(B,\Gamma(T,\mathcal O_T))
```

**Proof.**
For the polynomial ring, since each polynomial is a finite sum and each monomial is a finite product, substituting an assignment of values $(r_l)_{l\in L}\in R^L$ for the variables defines a $k$-algebra homomorphism. Since any $k$-algebra homomorphism is uniquely determined by the images of the generators $t_l$, this gives the first bijection.

The symmetric algebra $\mathrm{Sym}_k Q$ is constructed as the quotient of the tensor algebra by the two-sided ideal generated by all elements of the form $u\otimes v-v\otimes u$. A linear map $Q\to R$ sends pure tensors to products of values, defining a ring homomorphism from the tensor algebra that factors through the quotient $\mathrm{Sym}_k Q$ by commutativity of $R$. The inverse map is restriction to the degree-$1$ component $Q\hookrightarrow\mathrm{Sym}_k Q$.

For the final statement, restrict a ring homomorphism $B\to\Gamma(T,\mathcal O_T)$ to each affine open subset $W=\mathrm{Spec}\,R$ of $T$, and construct a scheme morphism $W\to\mathrm{Spec}\,B$ via preimages of prime ideals and localized ring homomorphisms. Covering the overlap of two affine opens by affine open subsets, the local morphisms agree because they arise from restrictions of the same global sections, so they glue to a scheme morphism $T\to\mathrm{Spec}\,B$. Conversely, a scheme morphism induces a pullback ring homomorphism on global sections. These constructions are mutually inverse on affine open subsets, hence mutually inverse over general $T$. □

**Lemma B.3 (Base change and equations).**
For any ring homomorphism $R\to R'$, direct sums, tensor products, cokernels, and symmetric algebras commute with base change $-\otimes_R R'$ via their canonical natural isomorphisms. In particular, if $A$ is an $R$-algebra and $I=(f_i)\subseteq A$ is an ideal, there is a natural isomorphism

```math
(A/I)\otimes_R R'
 \cong (A\otimes_R R')/(f_i\otimes 1\mid i)
```

**Proof.**
Elements of a direct sum are finite sums and therefore commute directly with the bilinear relations of tensoring. The associativity isomorphism for tensor products is given by rebracketing pure tensors and its inverse. A cokernel is obtained by quotienting generators by relations, and by right exactness of the tensor product, tensoring yields the quotient by the images of the same relations. Commutation for symmetric algebras follows either by applying the universal property of Lemma B.2 to both sides with arbitrary $R'$-algebras as test objects, or by transporting the generators and commutativity relations of the tensor algebra directly. The final isomorphism also follows because $R'$-algebra homomorphisms out of either side correspond to pairs of ring homomorphisms $A\to C$ sending all $f_i$ to $0$ and $R'\to C$ agreeing over $R$. All of these arguments hold for an arbitrary ring homomorphism without assuming flatness. □

Note that the final formula of this lemma uses the **image** of the module $I\otimes_R R'$ inside $A\otimes_R R'$ (i.e., the ideal it generates); whether the map $I\otimes_R R'\to A\otimes_R R'$ is injective is a separate condition. Retaining the primitive generators $f_i$ of the residuals allows one to construct the ideal generated by their images directly under any base change.

## B.2 Faithfully Flat Coefficient Descent

To prove in Chapter 6 that families of modules and operations form fppf stacks, effective descent for modules and morphisms along faithfully flat ring homomorphisms is essential. We first lay down the basic definitions.

A ring homomorphism $A\to B$ is **faithfully flat** if the functor $B\otimes_A-$ is exact and $B\otimes_A M=0$ implies $M=0$. By exactness and faithfulness, injectivity, surjectivity, and bijectivity of a map of $A$-modules can be tested after tensoring with $B$.

A **descent datum** on a $B$-module $N$ is a $B\otimes_A B$-linear isomorphism

**Equation (B.1)**

```math
\theta:N\otimes_A B\xrightarrow{\sim}B\otimes_A N
```

satisfying the cocycle condition $\theta_{12}\theta_{01}=\theta_{02}$ on the triple tensor product. Here the first factor of $B$ acts on $N$ in $N\otimes_A B$, the second factor of $B$ acts on $N$ in $B\otimes_A N$, and the subscripts indicate the positions of $N$ in the triple tensor product. A morphism of descent data is a $B$-linear map commuting with the isomorphisms $\theta$.

**Lemma B.4 (Effective descent for modules and all linear maps).**
For a faithfully flat ring homomorphism $A\to B$, the category of $A$-modules is equivalent to the category of descent data on $B$-modules. The $A$-module $M$ descended from a descent datum $(N,\theta)$ and the comparison isomorphism are given by

**Equation (B.2)**

```math
M=\{n\in N\mid\theta(n\otimes 1)=1\otimes n\},
\qquad B\otimes_A M\xrightarrow{\sim}N,\quad b\otimes m\longmapsto bm
```

**Proof.**
First set $\rho:N\to B\otimes_A N$ by $\rho(n)=\theta(n\otimes 1)$. By $B\otimes_A B$-linearity of $\theta$, we have $\rho(bn)=(b\otimes 1)\rho(n)$. Pulling back the cocycle condition $\theta_{12}\theta_{01}=\theta_{02}$ along the diagonal map $B\otimes_A B\otimes_A B\to B$ identifying the three factors yields an automorphism $a:N\to N$ satisfying $a^2=a$, which must therefore be the identity. From this we obtain two fundamental identities:

**Equation (B.3)**

```math
\mu\rho=\mathrm{id}_N,\qquad
(1\otimes\rho)\rho(n)=\sum_i b_i\otimes 1\otimes n_i
\quad\left(\rho(n)=\sum_i b_i\otimes n_i\right)
```

where $\mu(b\otimes n)=bn$, and the second identity is the evaluation of the cocycle condition at $n\otimes 1\otimes 1$.

Next we show that the map $\mu:B\otimes_A M\to N$ of Equation (B.2) is an isomorphism. By definition, $M$ is the equalizer of the two $A$-linear maps $\rho$ and $n\mapsto 1\otimes n$. By flatness of $A\to B$, $B\otimes_A M$ is the equalizer of $B\otimes_A N\rightrightarrows B\otimes_A B\otimes_A N$. By the second identity of Equation (B.3), $\rho(n)$ lies in this equalizer for every $n\in N$, defining a $B$-linear map $\beta:N\to B\otimes_A M$. The first identity of Equation (B.3) gives $\mu\beta=\mathrm{id}_N$, and for $m\in M$ we have $\rho(bm)=(b\otimes 1)(1\otimes m)=b\otimes m$, giving $\beta\mu=\mathrm{id}_{B\otimes_A M}$. Hence Equation (B.2) is an isomorphism, and the same formula shows it is compatible with the descent data.

Conversely, starting from an $A$-module $M_0$ and equipping the extended module $B\otimes_A M_0$ with the canonical descent datum (identifying the two pullbacks by moving the scalar factor), we check that its equalizer coincides with $M_0$. For this it suffices to prove exactness of the sequence

```math
0\longrightarrow M_0\longrightarrow B\otimes_A M_0
\rightrightarrows B\otimes_A B\otimes_A M_0
```

Tensor this sequence on the left with another copy of $B$, and write $i'(b\otimes m)=b\otimes 1\otimes m$ for the first map and $d'(b_0\otimes b_1\otimes m)=b_0\otimes b_1\otimes 1\otimes m-b_0\otimes 1\otimes b_1\otimes m$ for the difference of the next two maps. The maps

```math
s_0(b_0\otimes b_1\otimes m)=b_0 b_1\otimes m,\qquad
s_1(b_0\otimes b_1\otimes b_2\otimes m)=b_0 b_1\otimes b_2\otimes m
```

satisfy $s_0 i'=\mathrm{id}$ and $s_1 d'=i' s_0-\mathrm{id}$. Hence $i'$ is injective, and $d'(z)=0$ implies $z=i's_0(z)$, so the tensored sequence is exact. Faithful flatness reflects this exactness back to the original sequence, showing that the equalizer is precisely $M_0$.

Finally, we check the correspondence on morphisms. A morphism of descent data $f:(N,\theta)\to(N',\theta')$ sends the equalizer $M$ of Equation (B.2) into $M'$, hence induces an $A$-linear map $M\to M'$ by restriction whose scalar extension agrees with $f$ under the isomorphism of Equation (B.2). Conversely, the scalar extension of any $A$-linear map commutes with the canonical descent data. These two constructions are mutually inverse and preserve identities and composition. □

We next confirm that finite local freeness, rank, tensor operations, and structure-preserving morphisms used in Chapter 6 all descend by the same mechanism.

**Lemma B.5 (Finite local freeness, tensors, and operations).**
In the setting of Lemma B.4, if $N$ is a finite locally free $B$-module, then the descended $A$-module $M$ is also finite locally free, and a constant rank $n$ descends as well. Moreover, tensor products, linear and multilinear operations, designated elements, equalities of tensor expressions of the same type, and all maps preserving them descend via the same descent.

**Proof.**
First, we verify by clearing denominators that a finite locally free $B$-module $N$ over an affine base is finitely presented and flat. Choose finite bases of $N_{f_i}$ over finitely many basic open subsets $D(f_i)$ covering $\mathrm{Spec}\,B$, and clear denominators to lift them to elements of $N$, obtaining a $B$-linear map $B^r\to N$. Its cokernel vanishes upon localization at each $f_i$, and since the powers of $f_i$ annihilating each element generate the unit ideal, the cokernel itself is $0$ (so the map is surjective). Let $K$ be its kernel; each $K_{f_i}$ is the kernel of a split surjection onto a finite free module and is therefore finitely generated. Clearing denominators of these generators and collecting them shows by the same argument that $K$ is finitely generated, so $N$ is finitely presented. Likewise, the kernel of tensoring any injection with $N$ vanishes after localizing at each $f_i$, so $N$ is flat.

Second, we descend finite generation, finite presentation, and flatness along the faithfully flat ring homomorphism $A\to B$. Express each of finitely many generators of $B\otimes_A M\cong N$ as a finite sum of pure tensors, and let $M'\subseteq M$ be the submodule generated by the finite set of elements of $M$ appearing in them. Then $B\otimes_A(M/M')=0$, so faithfulness gives $M=M'$, proving that $M$ is finitely generated. Next let $K$ be the kernel of a surjection $A^r\twoheadrightarrow M$. By flatness, $B\otimes_A K$ is the kernel of $B^r\twoheadrightarrow N$, which is finitely generated because $N$ is finitely presented. Applying the preceding argument to $K$ shows $K$ is finitely generated, so $M$ is finitely presented. Furthermore, for any injection $L\hookrightarrow L'$, tensoring with $M$ and then with $B$ yields an injection by flatness of $N$; by faithfulness, tensoring with $M$ alone is already injective, so $M$ is flat.

Third, we verify that a finitely presented flat $A$-module $M$ is locally free and inherits constant rank $n$. For each prime ideal $\mathfrak p\in\mathrm{Spec}\,A$, lift a basis of $M_{\mathfrak p}\otimes_{A_{\mathfrak p}}\kappa(\mathfrak p)$ over the residue field $\kappa(\mathfrak p)$ of the local ring $A_{\mathfrak p}$ to finitely many elements of $M_{\mathfrak p}$; by Nakayama's lemma, these generate $M_{\mathfrak p}$. The kernel of the resulting surjection is finitely generated, and by flatness of $M_{\mathfrak p}$ the short exact sequence remains exact after tensoring with the residue field. Since a basis was chosen over the residue field, the tensored kernel is $0$, so a second application of Nakayama's lemma forces the kernel to be $0$ (here Nakayama's lemma follows because the determinant of the relation matrix $I-C$ on finitely many generators is a unit in a local ring). By finite presentation, these finitely many generator and relation equations hold over a basic open neighborhood $D(f)$ for some $f\notin\mathfrak p$, so $M$ is finite free on that neighborhood. Because the faithfully flat map $\mathrm{Spec}\,B\to\mathrm{Spec}\,A$ is surjective and the dimension of a finite-dimensional vector space is invariant under field extensions of residue fields, a constant rank $n$ of $N$ transfers directly to $M$.

Note also that a finite locally free module over an affine base is finitely generated projective (used in base change of kernel presentations in Chapter 6). Indeed, choosing bases and dual bases over finitely many basic open subsets and clearing denominators expresses the identity multiplied by a sufficiently high power of each covering element as a finite sum of maps of the form $m\mapsto\lambda(m)v$. Since these powers generate the unit ideal, taking an appropriate linear combination expresses the identity itself as such a finite sum, and this dual-basis formula provides a right inverse to a surjection from a finite free module, proving projectivity.

Finally, we verify descent of tensor products, operations, Laws, and morphisms. The descent datum on a tensor product is formed by tensoring the two isomorphisms $\theta_1,\theta_2$ and permuting factors; by the isomorphisms of Lemmas B.3 and B.4, its descent agrees with $M_1\otimes_A M_2$. An operation is a morphism of descent data from this tensor product to the output module, hence descends uniquely by Lemma B.4; designated elements descend similarly as linear maps $A\to M$. Equalities of tensor expressions follow by faithfulness from the vanishing of the difference of the two descended maps after tensoring with $B$. The same commutativity equations for all structure-preserving morphisms are checked by faithfulness, and when surjectivity is imposed on a map, it is checked by the vanishing of its cokernel after tensoring. □

## B.3 Sheaves, Charts, and Relative Spec

Finally, we extend descent over affine rings to fppf covers of general schemes, and establish gluing of open charts and the construction of relative $\mathrm{Spec}$.

The coefficient-direction localities used in Part II are Zariski open covers and the fppf topology. Over an affine base, an fppf cover is described locally by a jointly surjective family of flat, finitely presented affine morphisms of schemes. When a finite subfamily covers the base, setting $B$ to be the finite product of the corresponding algebras yields a faithfully flat homomorphism from the base ring to $B$. Here we use the standard theorem of scheme theory that a flat, locally finitely presented morphism of schemes is open after any base change. Restricting a general fppf cover to an affine base and covering each covering object by open subsets mapping as finitely presented affine morphisms, their images form open subsets covering the base; by quasi-compactness of the affine base, finitely many suffice. Lemma B.4 applies to this finite refinement.

Executing this procedure over each affine open subset of the base scheme and gluing the resulting isomorphisms on overlaps yields fppf descent for quasi-coherent modules. Specifically, pulling back the module descended from a chosen finite refinement to each original covering object and comparing with the original module over the fiber product with the refinement, the comparison isomorphism descends uniquely by full faithfulness of Lemma B.4. Given two different refinements, the identity on their common refinement induces a unique comparison isomorphism, and these uniqueness statements guarantee agreement on overlaps and the cocycle condition on triple overlaps. For Zariski covers, one may also define sections of a module sheaf directly as compatible families of local sections, which restricts on each affine open to the equalizer of Lemma B.4. Applying Lemma B.5 in addition yields descent for finite locally free modules, primitive operations, and all structure-preserving morphisms. This is the foundation for coefficient descent in Chapter 6.

**Lemma B.6 (Gluing of open charts).**
Suppose we are given a family of schemes $(U_i)$, open subschemes $U_{ij}\subseteq U_i$, and isomorphisms $\varphi_{ij}:U_{ij}\xrightarrow{\sim}U_{ji}$ satisfying the identity, mutual-inverse, and triple-overlap cocycle conditions, such that $\varphi_{ij}$ maps $U_{ij}\cap U_{ik}$ onto $U_{ji}\cap U_{jk}$. Then one can construct a scheme $M$ in which each $U_i$ embeds as an open subscheme. Families of module sheaves and morphisms satisfying the same cocycle conditions likewise glue into module sheaves and morphisms on $M$.

**Proof.**
Identify points in the disjoint union $\coprod_i U_i$ via $x\sim\varphi_{ij}(x)$. By the cocycle conditions, this is a coherent equivalence relation that identifies no two distinct points within the same $U_i$. Endow the quotient space with the topology in which open subsets of each $U_i$ are open. Defining the structure sheaf on an open subset $W$ to consist of families of functions on $W\cap U_i$ agreeing via $\varphi_{ij}$ on overlaps yields a sheaf whose restriction to each $U_i$ agrees with the original structure sheaf. Hence the local ring at every point is isomorphic to the local ring in the corresponding chart, so the resulting locally ringed space is a scheme. Module sheaves are constructed similarly as families of compatible sections, and morphisms act componentwise on each chart, with local commutativity equations holding globally. □

**Lemma B.7 (Relative Spec of a quasi-coherent algebra).**
For a quasi-coherent $\mathcal O_T$-algebra $\mathcal C$ on a scheme $T$, one can construct an affine $T$-scheme $\mathrm{Spec}_T\mathcal C$. For any morphism of schemes $g:T'\to T$, there is a natural bijection

```math
\mathrm{Hom}_T(T',\mathrm{Spec}_T\mathcal C)
 \cong\mathrm{Hom}_{\mathcal O_{T'}\text{-}\mathrm{Alg}}(g^*\mathcal C,\mathcal O_{T'})
```

and this construction commutes with arbitrary base change.

**Proof.**
On each affine open subset $W=\mathrm{Spec}\,R$ of $T$, write $\mathcal C|_W=\widetilde C$ and form the affine morphism $\mathrm{Spec}\,C\to\mathrm{Spec}\,R$. Restriction to a basic open subset $D(f)\subseteq W$ corresponds to the localization $C_f$, whose $\mathrm{Spec}$ is the corresponding basic open subset of $\mathrm{Spec}\,C$. Covering the intersection of two affine open subsets by basic open subsets, these localization isomorphisms are coherent with respect to composition, so Lemma B.6 glues them into the desired $T$-scheme $\mathrm{Spec}_T\mathcal C$. The local universal property for ring homomorphisms is given by Lemma B.2, and by uniqueness these bijections glue to the global bijection above. Base change is constructed on affine opens by $C\mapsto C\otimes_R R'$, which commutes with localization and hence commutes globally. □

Finally, we extend this relative $\mathrm{Spec}$ construction to a quasi-coherent algebra $\mathcal C$ over an fppf stack $\mathcal B$. Applying the construction of Lemma B.7 to each test scheme $T\to\mathcal B$, we define the family of relative $\mathrm{Spec}$ by taking objects to be pairs consisting of a structure $b/T$ and an algebra homomorphism $b^*\mathcal C\to\mathcal O_T$, and morphisms to be structure isomorphisms commuting with the algebra homomorphisms. The base structure $b$ descends by the stack property of $\mathcal B$, and the algebra homomorphism descends uniquely by module and map descent (Lemma B.4) together with descent of multiplication, unit, and their preservation equations (Lemma B.5). Hence this family forms an fppf stack whose fiber over a fixed structure $b$ is the affine $T$-scheme of Lemma B.7. The relative $\mathrm{Spec}$ of Chapter 6 (Theorem 6.10) is defined by this construction.

[Overview](../) · [Part II](../) · [Notation](../notation/)
