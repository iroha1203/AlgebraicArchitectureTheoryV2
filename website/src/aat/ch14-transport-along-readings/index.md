---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 14: Transport along Readings and Coefficients"
heading: "Chapter 14: Transport along Readings and Coefficients"
eyebrow: "Part V · Chapter 14"
abstract: "Constructs coherent transport of realizations, readings, Atom observations, and constrained solution families along theory interpretations, exact reading correspondences, and coefficient ring morphisms."
description: "Chapter 14 of the AAT/SHIGURE monograph: compatibility of theory pullback and base change across realization schemes, strong opcartesian transport, left adjoints for multilinear equational theories, transport of constrained solution families, and homological criteria for linear domains."
order: 119
llmsLabel: "AAT Ch. 14: Transport along Readings and Coefficients"
sourcePath: "docs/aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md"
---

To reinterpret the same operation or repair under a different vocabulary or coefficient ring, one must first specify explicitly which data are being moved.
A theory interpretation pulls models back in the opposite direction, a morphism of coefficient rings extends carriers, and a change of reading alters observed values or the set of declarations being read.
In this chapter, we compare these transports from primitive expressions and construct a framework that lifts them coherently to the entirety of changes and to constrained solution families.
Notation follows [Notation](../notation/), and semantic categories are those of [Setting 7.1](../ch07-semantic-changes-and-composition/).

## 14.1 Theory Pullback and Coefficient Realizations, Readings, and Atom Observations

First, we show that model pullback along a theory interpretation and change of coefficient ring are compatible with each realization scheme (copying, tensor, and finite locally free polynomial) as well as with readings and Atom observations.

**Setting 14.1 (Inputs to be compared).**
Take a theory interpretation $u:\mathbb T\to\mathbb T'$, a pair of contexts containing the support of its translation, a realization scheme $\sigma$, and a morphism of commutative rings $b:R\to R'$.
For pullbacks of set-valued models, we use [Theorem 2.4](../ch02-models-and-morphisms/).
For coefficient realizations, we use the functor $u^*$ for admissible interpretations from Setting 7.1, and construct its primitive expressions and coefficient comparisons in each realization scheme below.
Base change is given by the construction rule $B_b$ of Chapter 4. The two objects to be compared are

```math
B_bu^*A,\quad u^*B_bA
\quad\text{in }\mathcal A_{\mathbb T,\sigma}(U,R'),
\qquad A\in\mathcal A_{\mathbb T',\sigma}(U',R).
```

Here, a reading includes the following data:

- A family of declarations to be read together with tuples of inputs.
- Observation maps $o_A:X_s(A)\to O$.
- A specification of which values of Laws are read.

A change of observation codomain $v:O\to O'$ replaces the observation $o_A$ with the composite $vo_A$.
This gives a functor between semantic categories fixing value sorts, without requiring any modification of the state carriers themselves.
On the other hand, a reading that drops declarations uses restriction to a context closed under dependencies and the supports of Laws.
A general reading morphism is defined by combining these two operations with state maps $h_A$ and requiring the commutativity equation $o'_{FA}h_A=vo_A$ for every primitive observation.

An observed Atom is a fact equipped with a declaration name, type-compatible inputs, and its operation value or holding relation.
In a translation into terms, we observe the value graph of the translated term.
When a single operation is translated into a composite of multiple primitive operations, we distinguish between its value graph and the individual occurrences of primitive operations appearing inside it.
What the comparisons below transport are observations of the specified inputs, value graphs, and relations.
Moreover, when using a reading that records witnesses of existential formulas, those witnesses are also included in the input data.

The next theorem shows that in all three major coefficient realization schemes, theory pullback $u^*$ and base change $B_b$ commute up to a natural isomorphism constructed from primitive carriers.

**Theorem 14.2 (Compatibility of theory pullback with realizations and observations).**
For each of the following realization schemes and admissible interpretations, one can construct from the primitive carrier constructions a natural isomorphism

```math
\chi_{b,u,A}:B_bu^*A\xrightarrow{\sim}u^*B_bA.
```

This isomorphism preserves total operations, quantities, specified domains and partial operations on them, evaluations of Laws, and specified Atom observations, and is compatible with identities and compositions of both base changes and theory interpretations.

1. In the **copying scheme**, we use the locally split realizations of Chapter 4 and the interpretations by positive formulas of Chapter 1.
2. In the **tensor scheme**, we take translations of operations to be tensor expressions of the same type built from identities, permutations, tensor products, compositions, finite sums, and scalar multiplications. When relations or domains are used, we assume that the inclusions of the specified submodules remain injective under the base change under consideration, and that the intersections and kernels appearing in the translation also commute with that base change. Note that interpretations that match split domain names directly satisfy this condition automatically.
3. In the **finite locally free polynomial scheme**, we use translations of total operations by polynomial terms and take a class of objects accommodating the degrees after translation. Laws are taken to be polynomial identities holding over all coefficient algebras.

Moreover, writing $\mathrm{Real}_{\sigma,R}$ for the realization functor from native structures, the same rules yield a natural isomorphism $\mathrm{Real}_{\sigma,R}(u^*A)\cong u^*\mathrm{Real}_{\sigma,R}(A)$.
In the tensor scheme, however, we impose the universal input condition of [Proposition 4.10](../ch04-coefficient-realizations/) on the Laws for native structures.

**Construction and Proof.**
We construct the natural isomorphism $\chi_{b,u,A}$ for each of the three realization schemes and verify structure preservation and coherence.

First, consider a locally split presentation in the copying scheme. In this presentation, the sort carriers at both ends of the comparison coincide with $\underline{X_{u(s)}(A)}_{R'}$.
Hence we define the comparison map on each component to be the identity map.
Since the output of a term lands in the component obtained by evaluating the same translation expression on the same original input, operations are preserved.
Positive formulas expressing relations and domains are interpreted via finite intersections, sums of subsheaves, and images of projections; because inverse image of sheaves preserves all of these operations, the same subsheaf is obtained at both ends.
Let $\phi_{ij}$ be the gluing isomorphisms of the locally split presentation. Since the comparison on each presentation is the identity and extraction of sort components and inverse image of sheaves act naturally on morphisms, $B_bu^*(\phi_{ij})=u^*B_b(\phi_{ij})$ holds.
Thus, even when gluing involves permutations of state names, the comparison maps agree on overlaps and yield a global isomorphism. Inclusions of subsheaves corresponding to both sides of a Law are transported in the same way.

Next, consider the tensor scheme. The sort carriers at both ends are both $E_{u(s)}\otimes_RR'$, and we define the comparison map on tensor products of inputs by

```math
(x_1\otimes r'_1)\otimes\cdots\otimes(x_m\otimes r'_m)
\longmapsto (x_1\otimes\cdots\otimes x_m)\otimes\prod_i r'_i.
```

This is well-defined because it preserves the $R'$-balanced relations, and its inverse is given by collecting the coefficients of pure tensors into one place.
Transporting primitive operations along this isomorphism and inducting on the syntax of tensor expressions shows that the maps obtained before and after translation coincide.
For specified submodules, using the assumed commutativity of inclusions, intersections, and kernels with base change implies that partial operations are carried to maps on the same domain.
Since the two maps defining a Law are sent by the same isomorphism, their equality is preserved.

When using a presentation by generators $E_s=R^{m_s}/K_s$, the comparison map can also be written out explicitly, namely as

```math
(R^{m_s}/K_s)\otimes_RR'
 \longrightarrow R'^{m_s}/\mathop{\mathrm{im}}(K_s\otimes_RR'),
\qquad [x]\otimes r'\longmapsto[b(x)r'].
```

Its inverse is given by the $R'$-linear map sending the equivalence class $[e'_i]$ of a standard basis vector to $[e_i]\otimes1$, i.e., $[r'e'_i]\mapsto[e_i]\otimes r'$.
Because the quotient module relations and the tensor product relations each guarantee the well-definedness of the other map, both composites are identity maps.
For finite locally free carriers, we construct this comparison formula over local trivializations and glue using commutativity with base change.

Furthermore, in the polynomial scheme, we send primitive coefficients by the ring morphism $b$ over local trivializations and expand term substitutions.
Since a ring morphism preserves finite sums and products, the same family of coefficients is obtained regardless of the order of computation.
Because changes of basis are expressed as linear substitutions, the same computation descends directly to yield a global isomorphism.

Quantities and ring-valued residuals are evaluated by the same primitive expressions.
For images of original inputs we have $\rho_{B_bA}(\gamma_b)=b(\rho_A(\gamma))$, and for translations along a theory interpretation we have $\rho_{u^*A}(\gamma)=\rho_{A,u\ell}(\gamma)$.
The same commutativity holds when observations are included as primitive quantities.
For an additional reading change $v$, composing the commutativity equation $o' h=vo$ and transporting input tuples and output tuples yields the correspondence of Atom facts. When the correspondence is invertible, the holding of relations and domains is also reflected.
Finally, naturality in morphisms follows from the commutativity equations for the same sort maps, and compatibility with units and with 2-fold and 3-fold compositions follows immediately from multiplication of coefficients of pure tensors or composition of the same ring morphisms on polynomial coefficients. $\square$

The following example concretely shows that the hypothesis of "commutativity of inclusions and kernels with base change" imposed in the tensor scheme of Theorem 14.2 cannot be dropped.

**Example 14.3 (Change of domains and information).**
Take $2\mathbb Z\hookrightarrow\mathbb Z$ as the inclusion of the domain of a partial operation.
Applying the tensor product along the base change $\mathbb Z\to\mathbb F_2$ turns the source into $\mathbb F_2$, but the induced map becomes the zero map.
Hence, after base change, it can no longer be used directly as a submodule inclusion.
Moreover, whereas $\ker(2:\mathbb Z\to\mathbb Z)=0$, the kernel after base change becomes $\mathbb F_2$, so it does not commute with taking kernels either.
The domain conditions imposed in Theorem 14.2 are necessary to exclude these two degenerate phenomena.
Note also that the scalar extension functor itself does not necessarily give an equivalence of categories: indeed, the morphism $\mathbb Z\xrightarrow{2}\mathbb Z$ is not an isomorphism over $\mathbb Z$, yet becomes an isomorphism upon extending scalars to $\mathbb Q$.

## 14.2 Universality of Transport

In the previous section we treated theory pullbacks involving translations into general terms. In this section we fix a realization scheme and a coefficient ring, and characterize transport along invertible correspondences between primitive declarations by the existence and universality of strongly opcartesian morphisms over exact morphisms of the base category.

**Construction 14.4 (Transport along invertible primitive correspondences).**
Fix a realization scheme and a coefficient ring. We define the base category $\mathcal B$ of readings used in this section as follows.

- An **object** $b$ is a tuple consisting of typed primitive declarations, a presentation of Laws, observation indices and value objects $O_j$, and declaration supports.
- A **morphism** $u:b\to c$ consists of a typed map sending primitive declarations to primitive declarations of the same kind, together with maps $w_{u,j}:O_j\to O_{u(j)}$ between the value objects of each observation and quantity, satisfying the following conditions:
  1. It preserves input-output types of primitive operations, arities of relations and domains, inputs and expressions of Laws, and inclusion relations of declaration supports.
  2. The map on fixed coefficient sorts is the identity, and whenever value objects carry operations, $w_{u,j}$ preserves those operations.
  3. When both sides of a Law and the values of constants are sent by the same $w_{u,j}$, the corresponding Law is derivable from the target presentation. Here derivability is a condition for being a morphism; a specific choice of derivation is not part of the data of the morphism.
- **Identities and composition**: Identities are given by identity correspondences, and composition is given by composing the declaration correspondences and the value maps separately. Preservation of Laws is verified by substituting derivations. Since preservation of types and expressions is maintained under composition and componentwise composition is associative, $\mathcal B$ forms a category.

Note that theory interpretations mapping into general terms were treated in Section 14.1; in this section we use these correspondences between primitive declarations.

A base morphism $e:b\to b'$ is called **exact** if the correspondences of primitive declarations, Law inputs, and observed Atom indices, as well as all value maps $w_{e,j}$, are invertible, and the inverse correspondence also satisfies all of the above type, expression, support, and Law conditions.
In this case the inverse $e^{-1}$ is also a morphism in the base category $\mathcal B$.
Note that if the same Atom fact is reported multiple times from an external set of observation inputs, we treat that reporting map as auxiliary data and use the family of resulting Atom facts in the base and realizations.
Because exactness is imposed on the correspondence of this family, we do not require bijectivity on the entire external input set.

Next, we construct the total category $\mathcal E$ over the base category $\mathcal B$ as follows. Fixed coefficient sorts are fixed by base morphisms, and the carrier component of every morphism on those sorts is taken to be the identity map.

- **Objects** are pairs $(b,A)$, where $A$ is a realization satisfying all Laws of the base $b$.
- **Morphisms** $(u,h):(b,A)\to(c,B)$ are pairs consisting of a base morphism $u:b\to c$ and carrier maps $h_s:X_s(A)\to X_{u(s)}(B)$ for each sort, satisfying:
  1. For each primitive operation $f$, $h_t f_A=f_{u(f),B}h_{\boldsymbol s}$ holds.
  2. For relations and domains, inclusion of images holds, and for partial operations, the same commutativity equation as above holds on their domains.
  3. For observations and quantities, $o_{u(j),B}h_{\boldsymbol s}=w_{u,j}o_{j,A}$ holds. Here $h_{\boldsymbol s}$ denotes the product or tensor-product map corresponding to the input type of the primitive expression.
  4. The same correspondence is imposed on Law values and on inputs and value graphs of specified Atoms.
- **Composition, identities, and projection**: Composition is defined by $(v,k)(u,h)=(vu,(k_{u(s)}h_s)_s)$, and identities are given by componentwise identities. Substitution of preservation equations and transitivity of inclusions show that composites are again morphisms, and the projection $p(b,A)=b$, $p(u,h)=u$ defines a functor $p:\mathcal E\to\mathcal B$. The fiber over a base object $b$ contains all structure-preserving morphisms in its semantic category.

For an exact base morphism $e:b\to b'$, we construct the forward transport functor $e_!$ and the backward functor $e^*$.
First, as a canonical reindexing presentation, set $(e_!A)_{s'}=X_{e^{-1}s'}(A)$, reinterpret operations, relations, and domains via the inverse name correspondence, and set observations to $w_{e,j}o_{j,A}$.
The inverse functor $e^*$ is defined by applying the same formulas to $e^{-1}$ and pulling observations back via $w_{e,j}^{-1}$. On morphisms, we likewise reindex the same sort maps. In this presentation, the round-trip composites are strict identities on each primitive component.

Let us formulate this further to include re-choosing coordinates (carriers). For each object $A$ and each sort $s$, specify a carrier $Y_{A,e(s)}$ of the same kind and an isomorphism $t_{A,s}:X_s(A)\xrightarrow{\sim}Y_{A,e(s)}$, and take $Y_{A,e(s)}$ as the transported carrier.
On fixed coefficient sorts, set $Y_{A,e(s)}=X_s(A)$ and $t_{A,s}=\mathrm{id}$. Abbreviating $t_s=t_{A,s}$ below, define operations, domains, and observations by

```math
f_{e_!A}=t_t f_A(t_{s_1}^{-1},\ldots,t_{s_m}^{-1}),\qquad
D_{e(p)}^{e_!A}=t_{\boldsymbol s}(D_p^A),\qquad
o_{e_!A}=w_e\,o_A t_{\boldsymbol s}^{-1}.
```

Relations are similarly defined as images under $t_{\boldsymbol s}$, and partial operations are conjugated on their domains. Indices of Laws and observations, as well as supports of restrictions, are transported simultaneously.
For a morphism $h:A\to B$, we apply the same conjugation and set $e_!h=t_B h t_A^{-1}$.

Then the canonical morphism $\iota_{e,A}:A\to e_!A$ consists of the base name correspondence $e$ together with the carrier isomorphisms $t_s$.
The functor with re-chosen coordinates is naturally isomorphic to the initial reindexing presentation via $t_A$, and the inverse functor $e^*$ as well as the unit and counit of the adjunction are transported through this natural isomorphism.

**Theorem 14.5 (Strong opcartesianness of exact transport).**
The realization $e_!A$ obtained in Construction 14.4 satisfies all required Laws, and the canonical morphism $\iota_{e,A}:A\to e_!A$ is strongly opcartesian with respect to the projection $p:\mathcal E\to\mathcal B$.
That is, for any base morphism $v:b'\to c$ and any realization $Z/c$ over $c$, the map

```math
\{k:e_!A\to Z\mid p(k)=v\}
 \xrightarrow{\ k\mapsto k\iota_{e,A}\ }
\{h:A\to Z\mid p(h)=ve\}
```

is a bijection. Moreover, the forward functor $e_!$ and the backward name-reinterpreting functor $e^*$ form an adjoint equivalence.

**Proof.**
First, we verify that $e_!A$ satisfies all required Laws.
When term evaluation formulas are substituted into the conjugation definition, all intermediate $t^{-1}t$ factors cancel out.
Since relations and domains are defined as images under isomorphisms, both the interpretation of positive formulas and the satisfaction of Laws are preserved and reflected. The family of Atom facts is also transported directly by the exactness condition on inputs and the same conjugation.

Next, we prove strong opcartesianness (bijectivity of the map above).
Given a morphism $h:A\to Z$ over $ve$, define $k=h\,t^{-1}$ on each new sort and reindex by $e^{-1}$.
Substituting the conjugation definition into both sides of the operation-preservation equation reduces it to the operation-preservation equation for the original morphism $h$.
Since inputs to domains and relations can also be pulled back to the original carriers via $t^{-1}$, all preservation conditions there follow.
The same computation holds for value correspondences of quantities and observations, yielding $k\iota_{e,A}=h$.
Conversely, any morphism $k$ satisfying this equality is uniquely determined as $h\,t^{-1}$ by invertibility on all sorts and primitive indices. Thus existence and uniqueness of the factorization are established.

Finally, we check the adjoint equivalence.
In the inverse correspondence $e^*$, all value maps are also pulled back by $w_e^{-1}$, so the round trip returns all primitive data to their original values.
This yields natural isomorphisms $e^*e_!\cong1$ and $e_!e^*\cong1$.
The correspondence between Hom-sets simply renames the same carrier map components and is natural in both variables.
The unit and counit of the adjunction are given by the round-trip name correspondence and the maps restoring coordinates, and the triangle identities hold immediately from $t^{-1}t=1$. Thus an adjoint equivalence $e_!\dashv e^*$ is constructed. $\square$

This strong opcartesianness extends directly not only to single realizations, but also to diagrams and operation records consisting of finitely many realizations, morphisms, and witnesses.

**Corollary 14.5a (Transport of diagrams and operation records).**
Consider the category whose objects are records consisting of finitely many realizations, morphisms, witnesses, and commutativity equations among them, and whose comparison morphisms are structure-preserving morphisms on all components.
If all components are transported by the same exact correspondence $e$, then the canonical morphism between records is also strongly opcartesian with respect to the projection to the base category.
Moreover, if there is a fixed subdiagram, it is identified with its transported image.

**Proof.**
Apply the functor $e_!$ to the object components of a record and conjugation $t_Bht_A^{-1}$ to each edge $h:A\to B$.
In compositions along paths, intermediate $t^{-1}t$ factors cancel, so all commutativity equations are preserved, and witnesses are transported by the isomorphisms of the corresponding types.
Factorization of a record morphism through the canonical morphism is constructed by taking $h t^{-1}$ on each component.
Substituting this formula into the commutativity equations of adjacent edges reproduces the commutativity equations of the original record comparison.
The fixed-part and witness conditions are also pulled back by the inverse correspondence, so the constructed factor is a morphism in the category of records, and uniqueness on each component yields global uniqueness. $\square$

When identifying the concrete projections treated in Chapter 11 with projections of this category of records, these canonical morphisms can be used as the underlying edges.
Because a projection functor that forgets part of a record sends the canonical morphism to the canonical morphism of the remaining components, the same factorization is obtained for both projections of the tower.
Note that other conditions needed in Chapter 11, such as commutativity of projection kernels and invertibility of kernel transport, are verified separately for each operational system.

## 14.3 Identities, Composition, and Projections

In this section, after verifying the coherence of the exact transport constructed in the previous section, we investigate the scope and construction of left adjoints and mixed comparisons for general base changes and theory interpretations. These form the foundation for the Beck–Chevalley comparisons of Chapter 15.

**Proposition 14.6 (Coherence of canonical comparisons).**
For composable exact base morphisms $e,f$, there exist natural isomorphisms

```math
c_{f,e}:f_!e_!\xRightarrow{\sim}(fe)_!,\qquad
\epsilon:(1_b)_!\xRightarrow{\sim}\mathrm{Id}
```

uniquely determined by the conditions $c_{f,e,A}\iota_{f,e_!A}\iota_{e,A}=\iota_{fe,A}$ and $\epsilon_A\iota_{1,A}=1_A$.
Furthermore, they satisfy associativity for 3-fold compositions and the unit coherence conditions.
In addition, projection functors extracting realizations, all changes, and observations from records commute with the canonical comparisons transporting each primitive component.

**Proof.**
The composite of two strongly opcartesian morphisms is again strongly opcartesian by uniqueness of two-step factorization.
Factoring the two-step lift $\iota_{f,e_!A}\iota_{e,A}$ and the direct lift $\iota_{fe,A}$ through each other, both composites fix the same lift and hence equal the identity by uniqueness. This gives the natural isomorphism $c_{f,e}$. The same construction for the identity base morphism yields $\epsilon$.

The two paths expressing naturality with respect to a morphism $h:A\to B$ both equal $\iota_{fe,B}h$ when precomposed with the original lift, so they coincide by uniqueness in strong opcartesianness.
Similarly, for three composable exact base morphisms $e,f,g$, both sides of the associativity law

```math
c_{g,fe}\,g_!(c_{f,e})=c_{gf,e}\,c_{g,f,e_!(-)}
```

carry the 3-step lift to the direct lift and therefore coincide. The two unit coherence equations follow from the exact same uniqueness.
Finally, it is immediate from the formulas in Construction 14.4 that projection functors send canonical lifts to canonical lifts of the corresponding components. Hence the two paths after projection fix the same lift and coincide by uniqueness. $\square$

In the base-change direction, the composition comparison $B_cB_b\cong B_{cb}$ is given by multiplication of pure tensors, and exchange with declaration restriction is constructed by extracting the remaining components.
By Theorem 14.2, all of these are also compatible with theory-pullback comparisons via the same primitive formulas.
For exchanging declaration restriction with descent of coefficients, we use [Theorem 10.6](../ch10-descent-of-realizations-and-changes/).
Note here that while comparisons of objects built by descent are determined by uniqueness fixing local identifications, the transport comparisons of this section are determined by uniqueness fixing canonical lifts.

Next, we construct left adjoints for general base changes and interpretations of multilinear equational theories. First, we delineate the class of theories for which tensor extension is left adjoint to restriction of scalars.

**Lemma 14.6a (Adjunction between tensor extension and restriction of scalars).**
Fix a commutative ring $k$ and a multilinear equational theory $\mathbb T$ satisfying the following conditions:

- Every sort is a variable sort whose carrier may be an arbitrary module.
- Primitive operations are total multilinear operations from finitely many inputs to a single variable sort (0-ary operations, i.e., constant operations, are also allowed).
- Laws are equalities of tensor expressions from a common tensor input to a single variable sort, with scalars appearing in expressions taken from $k$.
- Quantities into fixed coefficient sorts, relations, domains of partial operations, and rank conditions on carriers are excluded.

Write $\mathop{\mathrm{Alg}}\nolimits_{\mathbb T}(R)$ for the category of models of this theory over a commutative $k$-algebra $R$.
Then, for any $k$-algebra morphism $b:R\to R'$, tensor extension $B_b:\mathop{\mathrm{Alg}}\nolimits_{\mathbb T}(R)\to\mathop{\mathrm{Alg}}\nolimits_{\mathbb T}(R')$ is left adjoint to restriction of scalars $U_b$.

**Proof.**
First, we show that for $B\in\mathop{\mathrm{Alg}}\nolimits_{\mathbb T}(R')$, the scalar restriction $U_bB$ again satisfies all Laws.
For a tensor word $\boldsymbol s$, take the canonical comparison map

```math
\pi_{\boldsymbol s}:\bigotimes_R U_b B_{s_i}
 \longrightarrow U_b\left(\bigotimes_{R'} B_{s_i}\right),\qquad
x_1\otimes_R\cdots\otimes_R x_m\longmapsto
x_1\otimes_{R'}\cdots\otimes_{R'}x_m.
```

For the empty word set $\pi_{\varnothing}=b:R\to R'$, and for a single sort take the identity map.
The operations of $U_bB$ are the original multilinear maps read over $R$, with 0-ary operations given by the original distinguished elements.
Then for every tensor expression $P:\boldsymbol s\to\boldsymbol t$, the commutativity equation $\pi_{\boldsymbol t}P_{U_bB}=U_b(P_B)\pi_{\boldsymbol s}$ holds.
Indeed, this is proved by induction on the syntax of expressions: by definition for primitive operations, by reordering pure tensors for permutations, by inserting intermediate comparisons for tensor products and compositions, and by linearity for finite sums and $k$-scalar multiplications.
Since by hypothesis the output of a Law is a single sort, the comparison $\pi_{\boldsymbol t}$ on the left-hand side is the identity, so $P_B=Q_B$ immediately implies $P_{U_bB}=Q_{U_bB}$.
Because morphisms remain structure-preserving under the same underlying maps, $U_b$ is a functor. That $B_b$ preserves Laws follows from the tensor calculation in Theorem 14.2.

Next, we construct the Hom-bijection of the adjunction.
Given an $R$-linear structure morphism $h:A\to U_bB$, define $\bar h(x\otimes r')=r'h(x)$.
This is a well-defined $R'$-linear map by the $R$-balanced relations.
Evaluating a primitive multilinear operation on both sides reduces in both cases to the product of input coefficients and the operation-preservation equation for $h$. For 0-ary operations we likewise have $\bar h(c_A\otimes1)=h(c_A)=c_B$.
Conversely, precomposing an $R'$-structure morphism with $x\mapsto x\otimes1$ recovers $h$.
These two assignments are mutually inverse and natural in morphisms on both sides.
The unit is given by $x\mapsto x\otimes1$ and the counit by $x\otimes r'\mapsto r'x$, and the triangle identities are verified directly on pure tensors. $\square$

In Lemma 14.6a, the hypothesis that "the output of a Law is a single sort" is indispensable.
For example, taking the ring morphism $\mathbb R\to\mathbb C$ and the Law $\mathop{\mathrm{swap}}\nolimits_{E,E}=1_{E\otimes E}$, the module $E=\mathbb C$ satisfies this Law over $\mathbb C$, whereas over $\mathbb R$ we have $1\otimes i\ne i\otimes1$, so it fails.
Nor can a $\mathbb Q$-valued quantity be pulled back to a $\mathbb Z$-valued quantity by restriction of scalars alone.
Thus, even when the general tensor transport of Theorem 14.2 holds, it does not by itself yield an adjunction with restriction of scalars.

Next, within the same class of multilinear equational theories, we construct a left adjoint to pullback along a theory interpretation via generators and relations.

**Construction 14.6b (Left adjoint along an interpretation of equational theories).**
Take an interpretation $u:\mathbb T\to\mathbb T'$ between two theories satisfying the conditions of Lemma 14.6a that sends sorts and primitive operations to tensor expressions of the same type and preserves derivations of Laws.
In the category of models allowing arbitrary modules on all variable sorts, a left adjoint $L_u^R$ to the pullback functor $u_R^*$ can be constructed by generators and relations.

**Construction and Proof.**
For $A\in\mathop{\mathrm{Alg}}\nolimits_{\mathbb T}(R)$, set the generator set for each sort $t$ of the target theory to be $P_t(A)=\coprod_{s:u(s)=t}|A_s|$, and denote its elements by $[s,a]$.
Collect all finite typed trees whose leaves are these elements and whose internal nodes are primitive operations of the target theory (regarding 0-ary operations as trees as well).
For each sort $t$, take the free $R$-module with basis consisting of all trees of type $t$, and define operations by extending tree grafting multilinearly.

Here, a family of submodules $(J_t)$ across sorts satisfying the condition that "whenever at least one input of an operation lies in $J$, its output lies in $J$ on the output sort" is called an **operational ideal**. Since an intersection of operational ideals is again an operational ideal, there exists a unique smallest operational ideal $J$ containing all three of the following kinds of elements:

- Differences obtained by substituting arbitrary inputs from the free algebra into both sides of a Law of the target theory.
- Elements imposing linearity: $[s,0]$, $[s,a+a']-[s,a]-[s,a']$, and $[s,ra]-r[s,a]$.
- Translation relations for each operation $f:(s_1,\ldots,s_m)\to t$ of the source theory: $[t,f_A(a_1,\ldots,a_m)]-u(f)([s_1,a_1],\ldots,[s_m,a_m])$.

By the operational-ideal condition and multilinearity, the operations of the target theory are well-defined on the quotient modules by $J$.
Lifting inputs to the free algebra and evaluating shows that all target Laws hold on the quotient. Define this quotient model to be $L_u^R A$.

The canonical map $\eta_A:a\mapsto[s,a]$ preserves linearity and source operations by the second and third relations above, hence defines a structure morphism $A\to u_R^*L_u^RA$.
Given any target model $B$ and source structure morphism $h:A\to u_R^*B$, there is a unique free-algebra homomorphism sending each generator $[s,a]$ to $h_s(a)$ and evaluating trees using the operations of $B$.
The three types of relation elements are sent to $0$ respectively because $B$ satisfies the target Laws, $h$ is linear, and $h$ preserves operations; therefore this homomorphism factors through the quotient to induce a unique structure morphism $\bar h:L_u^RA\to B$.
Conversely, precomposing $\bar h$ with $\eta_A$ recovers $h$.
This bijection is natural in both variables. A morphism $f:A\to A'$ is transported via $[s,a]\mapsto[s,f_s(a)]$, the counit is given by $[s,b]\mapsto b$, and the triangle identities follow by comparing images of generators. $\square$

For set-valued multi-sorted equational theories, the exact same construction holds upon replacing free modules by sets of terms and operational ideals by congruence relations.
On the other hand, a left adjoint does not necessarily exist for all theories containing positive existential formulas from Chapter 1.
For example, for the theory imposing only the existential formula $\exists x\,\top$ on a single sort, the forgetful functor is the inclusion of the category of nonempty sets into the category of sets.
If it had a left adjoint, its value on the empty set would be an initial object of the category of nonempty sets; however, from any nonempty set to a two-element set there are two distinct constant maps, so no initial object exists.

The two kinds of left adjoints obtained in Lemma 14.6a and Construction 14.6b are mutually compatible and yield mixed composition comparisons as follows.

**Proposition 14.6c (Mixed comparison of interpretations and coefficients).**
For theory interpretations as in Construction 14.6b and $k$-algebra morphisms, one can construct natural isomorphisms

```math
c_{v,u}:L_v^RL_u^R\xrightarrow{\sim}L_{vu}^R,\qquad
\delta_{b,u}:B_bL_u^R\xrightarrow{\sim}L_u^{R'}B_b.
```

Together with the composition comparison for base change, these are compatible with units and 3-fold compositions.
Consequently, considering the category whose base objects are pairs $(\mathbb T,R)$ and whose morphisms are pairs $(u,b)$, the functors $L_{(u,b)}=B_bL_u^R$ and $R_{(u,b)}=u_R^*U_b$ form an adjunction, and there exist canonical isomorphisms $L_{(v,c)}L_{(u,b)}\cong L_{(vu,cb)}$ for mixed compositions as well.

**Proof.**
First, applying the universal property of Construction 14.6b to the unit $\eta_A^{vu}:A\to(vu)^*L_{vu}^RA=u^*v^*L_{vu}^RA$ yields $L_u^RA\to v^*L_{vu}^RA$. Applying the same universal property for $v$ defines a structure morphism $c_{v,u,A}:L_v^RL_u^RA\to L_{vu}^RA$. By construction, this determines the image of every generator $[t,x]$, and in particular sends $[u(s),[s,a]]\mapsto[s,a]$.
Its inverse is obtained by extending $a\mapsto[u(s),[s,a]]$ via the universal property of Construction 14.6b.
Any $x\in L_u^RA$ is built from $[s,a]$ by operations and linear combinations, and an outer generator $[t,x]$ can be rewritten via the translation relations as an expression in the corresponding nested generators. Thus the entire object is generated by these nested generators under operations and linear combinations, so both composites are the identity on generators and hence on the whole object.

Next, define the mixed comparison $\delta_{b,u}$ and its inverse on generators by

```math
[s,a]\otimes r'\longmapsto r'[s,a\otimes1],\qquad
\left[s,\sum_j a_j\otimes r'_j\right]\longmapsto
\sum_j[s,a_j]\otimes r'_j,
```

respectively. The formula for the inverse preserves the $R$-balanced relations, and both formulas preserve the linearity relations.
Operation-preservation relations are preserved by the calculation of Theorem 14.2 for translated tensor expressions, and target Law relations are preserved because the objects on both sides satisfy the Laws.
Hence the universal properties of Construction 14.6b and Lemma 14.6a yield morphisms in both directions, and since both composites are the identity on generators, we obtain a natural isomorphism.

We check 3-fold coherence. For 3-fold theory interpretations, nested generators are sent to direct generators; for 3-fold base changes, coefficients of pure tensors are multiplied.
Two mixed paths combining interpretations and coefficients also yield the same translated expressions and products of coefficients on generators, so they agree on the entire object by generation. Units likewise fix generators.
The right adjoint is obtained by composing adjunctions, and the natural isomorphism $u_R^*U_b\cong U_bu_{R'}^*$ is given directly by the comparison map $\pi$ of Lemma 14.6a and induction for single outputs. $\square$

Note that an exact name correspondence $e$ corresponds to reindexing in this construction, and in the canonical coordinate presentation $B_be_!=e_!B_b$ holds strictly on every pure tensor.
When coordinates are re-chosen as in Construction 14.4, the comparison $B_be_!^RA\to e_!^{R'}B_bA$ is given by $t^{R'}_{B_bA}(t_A^R\otimes1)^{-1}$.
Since intermediate $t^{-1}t$ factors cancel in composition, canonical comparisons coherent with Proposition 14.6 are obtained for squares mixing name correspondences and base changes as well.

## 14.4 Comparing Readings and Coefficient Changes

We confirm with two examples how the general transport constructions developed so far manifest in concrete settings: renaming, view restriction of lenses, forgetting edges of protocols, and base change of ledger models.

**Example 14.7 (Names, views, and generating edges).**
1. **Bijection of Atom names**: Transporting all input tuples and operation graphs by the same bijection yields directly an exact transport of Construction 14.4. The composition of two renamings acts on the original names by the composite bijection, concretizing the composition comparison of Proposition 14.6.
2. **View restriction of a lens**: Take a lens $g:S\to V$, $p:S\times V\to S$, and a subset $j:W\hookrightarrow V$. Set $S_W=g^{-1}(W)$, $g_W:S_W\to W$, and $p_W(s,w)=p(s,jw)$. Substituting the three laws GetPut, PutGet, and PutPut into the original equations shows that $p_W$ takes values in $S_W$ and still satisfies all three laws after restriction. If a state morphism $h$ fixes the view and preserves the lens structure, then $g'h=g$ implies that $h$ maps $S_W$ into $S'_W$, and the restricted morphism preserves the three commutativity equations. Thus we obtain a view-restriction functor. For example, for a product $S=V\times C$ we have $S_W=W\times C$, and taking $V=\{0,1\}$, $W=\{0\}$, the states corresponding to the removed view are not included in the value $\{0\}\times C$ of this functor.
3. **Restriction of the generating graph of a protocol**: When selecting a subset of vertices and edges from the generating graph of a protocol, we restrict state diagrams along the inclusion functor into the generated execution category. When path relations are used, we first construct a functor from the chosen presentation into the original execution category. Forgetting an edge removes the commutativity condition for the corresponding operation from the morphism conditions. For instance, in a 1-vertex protocol with a swap operation on a 2-element set, after forgetting that edge a constant map becomes a structure-preserving morphism, even though it does not commute with the original swap operation. Therefore, reflecting the entire morphism set ($\mathrm{Hom}$) requires additional conditions.

**Example 14.8 (Public quantities and coefficients of a ledger).**
On a split ledger $R^2$, define the operation read by $q(x,y)=x+y$ and apply by $(x,y)\mapsto(x+u,y)$.
The state morphism $q:R^2\to R$ preserves apply and read of the single ledger.
The map $h(x,y)=(x+y,0)$, which changes the internal representation while preserving the public reading $o=q$, is idempotent and satisfies $qh=q$.
In this example, the operational system using $h$ as a semantic morphism has read and the identity operation.
That it also preserves apply above is confirmed by $h(x+u,y)=h(x,y)+(u,0)$.
On the other hand, if we add an operation compact given by $(x,y)\mapsto(x-t,y+t)$, then $h$ can be interpreted as a change that translates that operation to the empty word.
Moreover, since a ring morphism $b:R\to R'$ sends all matrices and coefficients of expressions, the state comparison and the public-quantity comparison form the same commutative square.

## 14.5 Transport to Constrained Solution Families

Finally, we provide a general mechanism for transporting the functors between semantic categories constructed in the preceding sections to the solution families $\mathcal F^{\partial}_{a,H,V}$ with admissible rules, fixed diagrams, and evaluation conditions defined in Chapter 8.

**Setting 14.9 (Data transporting primitive constraints).**
Take a functor $F:\mathcal A\to\mathcal A'$ between semantic categories constructed in the preceding sections, and set the endpoint $a' = F(a)$.
Between admissible rules $H,H'$ of Chapter 8, specify the following primitive transport data:

1. **Transport of records and rules**: Specify maps on types, parameters, records, and witnesses, requiring that they send admissible conditions $Q_i$ and domains of applicability $\Delta_r$ into their targets and commute with the rule interpretation formulas $F_r$ as well as with the generators and relations of comparisons. Maps on tuple types of multiple witnesses are taken to be tuples of component maps. Apply the component maps to all comparisons between records as well, requiring preservation of identities, compositions, inverses, and comparison preservation equations. This defines a functor on raw records $F_H:\mathcal B_H\to\mathcal B_{H'}$, which restricts to the category of admissible records by preservation of $Q_*$.
2. **Comparison of endpoints and fixed diagrams**: For the source and target endpoints ($\partial=s,t$) of admissible records, specify natural isomorphisms $\kappa_c^\partial:\partial'F_Hc\xrightarrow{\sim}F(\partial c)$ determined from the component transport comparisons. Require that the corresponding semantic morphism extracted from an admissible record commutes via these isomorphisms with the semantic morphism carried by $F$. Also send the fixed diagram $d:K_{\mathrm{fix}}\to\mathcal A$ to $Fd$, and its identifications to the images of each component.
3. **Transport of evaluations and evaluation conditions**: Evaluations are given by expressions applying finitely many operations to finitely many primitive readouts $e_\nu$ on records with fixed identifications. Assume that primitive readouts are invariant under comparison morphisms. Specify value maps $j_\nu$ for each primitive readout and a value map $j:E\to E'$ for the final output, and verify the commutativity equations with the value maps for each primitive readout and each operation on its type. For the subfunctors $V,V'$ representing evaluation conditions, impose $j(V)\subseteq V'$. Note that the transport equation for the full evaluation expression is derived from the primitive readouts in the theorem below.
4. **Commutativity with declaration restriction and base change**: When contexts and coefficients vary, also specify commutativity with the primitive transports of Chapter 8. Writing $\theta_{i,U,R}:X_i(U,R)\to X'_i(U',R')$ for the map on each type, impose for corresponding declaration restrictions $r,r'$ and base changes $b,b'$ that

   ```math
   r'\theta_{i,U,R}=\theta_{i,V,R}r,\qquad
   b'\theta_{i,U,R}=\theta_{i,U,\widetilde R}b.
   ```

   Here $U',R'$ are the inputs corresponding to $U,R$, and $V',\widetilde R'$ are the inputs corresponding to $V,\widetilde R$. Impose the same commutativity conditions on parameters, witnesses, all record comparisons, endpoint comparisons $\kappa^\partial$, fixed diagrams and their identifications, and each value map, coherently with the canonical comparisons for identities and compositions. When using pseudofunctor presentations, read these equalities through the specified comparison isomorphisms, including their unit and composition conditions.

These are strictly conditions on each primitive datum; naturality of the full functor of solution families is derived in the next theorem.

**Theorem 14.10 (Transport of readings and constrained solution families).**
From the data of Setting 14.9, for both fixed-source and fixed-target families ($\partial=s,t$), one can construct a functor between constrained solution families

```math
F_{a,H,V}^{\partial}:\mathcal F^{\partial}_{a,H,V}
 \longrightarrow\mathcal F^{\partial}_{Fa,H',V'},\qquad
(c,\alpha,e)\longmapsto(F_Hc,F(\alpha)\kappa_c^\partial,j(e))
```

such that the evaluation satisfies $\widetilde v'(F_Hc,F(\alpha)\kappa_c^\partial)=j\widetilde v(c,\alpha)$.
This functor is compatible with identifications of fixed diagrams, declaration restrictions, and base changes.
Moreover, when composition of records is defined via composition of state maps, substitution of word translations, and ordered pairs of witnesses, there is a natural isomorphism $F_H\mu_H\cong\mu_{H'}(F_H\times F_H)$ on composable pairs (this formula is read on the part where admissible and evaluation conditions continue to hold after composition, or on path families retaining each stage).

Furthermore, if the functor $F_H$ on the category of raw records and all comparison morphisms and the endpoint functor $F$ are both equivalences of categories, endpoint comparisons commute, and the admissible and evaluation conditions are both preserved and reflected, then the functor $F_{a,H,V}^{\partial}$ above is also an equivalence of categories.
Here **reflecting** the conditions means that

- $c\in Q_*\Longleftrightarrow F_Hc\in Q'_*$, and
- $\widetilde v(c,\alpha)\in V\Longleftrightarrow j\widetilde v(c,\alpha)\in V'$

hold. Note that since the evaluation condition is given as a subfunctor as in Chapter 8, no additional witness data arise.

**Proof.**
We divide the proof into four stages: construction of the functor, compatibility with composition, equivalence of categories, and compatibility with restrictions and base changes.

**1. Construction of the functor and transport of evaluation.**
Inducting on the syntax tree of the evaluation expression—with the commutativity equations for primitive readouts at the leaves and the commutativity equations for operations at the internal nodes—yields the claimed evaluation transport formula $\widetilde v'(F_Hc,F(\alpha)\kappa_c^\partial)=j\widetilde v(c,\alpha)$.
Similarly, inducting on the syntax tree using commutativity of rule interpretations and transport shows that generated candidate records also commute with transport.
For independently defined admissible records, preservation of $Q_*$ ensures that $F_Hc$ is admissible.
An endpoint isomorphism $\alpha:\partial c\cong a$ is sent to an isomorphism, and all commutativity equations of the fixed diagram are preserved.
From the evaluation transport formula and $j(V)\subseteq V'$, we have $j(e)\in V'$ matching the evaluation value of the same record, so the assignment on objects is well-defined.
For a morphism $\gamma:c\to c'$, applying $F$ to the fixed-identification condition $\alpha'\partial\gamma=\alpha$ and using naturality of the endpoint comparison $\kappa_{c'}^\partial\partial'F_H\gamma=F(\partial\gamma)\kappa_c^\partial$ gives the fixed-identification equation on the target side. Identities and compositions are preserved by $F_H$.

**2. Compatibility with record composition.**
Writing a change record as $c_i=(u_i,h_i,w_i)$ and its corresponding semantic morphism as $\ell_i=(u_i,h_i)$, the main component of the composite record is $(u_2u_1,\kappa_{u_1,u_2}\,u_1^*(h_2)h_1,(w_2,w_1))$.
Applying functoriality $F(\ell_2\ell_1)=F(\ell_2)F(\ell_1)$ to the transported semantic morphisms and the same word substitution to the translation components, the witness component becomes $(\theta w_2,\theta w_1)$ along either path.
When using pseudofunctor presentations, we insert the comparison isomorphisms of Theorem 14.2 and Proposition 14.6 to identify the two paths.
Since comparison morphisms between composite records are also expressed componentwise by the same formulas, we obtain the claimed natural isomorphism $F_H\mu_H\cong\mu_{H'}(F_H\times F_H)$.

**3. Equivalence of categories.**
Take any object $(c',\alpha',e')$ on the target side. By essential surjectivity of $F_H$, choose a record $c$ equipped with an isomorphism $\gamma:F_Hc\cong c'$.
By isomorphism invariance of the admissibility condition $Q'_*$, we have $F_Hc\in Q'_*$, and reflection of $Q_*$ first yields $c\in Q_*$.
Thus the endpoint $\partial c$ is defined.
Next, using full faithfulness of the endpoint functor $F$, pull back the composite isomorphism $\alpha'\partial'\gamma(\kappa_c^\partial)^{-1}:F(\partial c)\cong F(a)$ to a unique isomorphism $\alpha:\partial c\cong a$.
By isomorphism invariance and reflection of the evaluation condition, $(c,\alpha)$ satisfies all conditions on the source side, and for $e=\widetilde v(c,\alpha)$ we have $j(e)=e'$. Hence the functor is essentially surjective.
A morphism between two objects pulls back uniquely by full faithfulness of $F_H$, and faithfulness of the endpoint functor $F$ pulls back the fixed-identification equation as well.
Because $e_1=e_2$ follows automatically from the pulled-back comparison morphism and the comparison-invariance of evaluation in Construction 8.8, injectivity of the value map $j$ is not needed. Hence the functor is fully faithful, establishing equivalence of categories.

**4. Compatibility with declaration restriction and base change.**
For declaration restrictions, the two paths on raw records, parameters, and witnesses agree by the commutativity equations of Setting 14.9.
On generated candidates, using these equalities at the leaves and inducting via commutativity with rules yields the same evaluation records. On all independently given records, the same commutativity equation for type $*$ is used.
The two paths on comparison morphisms, fixed identifications, and evaluation values also agree by their respective primitive commutativity equations, so the functor is compatible with declaration restrictions on all objects and morphisms of the solution family.
The exact same computation applies to base changes. Using the composition conditions of the primitive comparisons for 2-fold restrictions and base changes, and their unit conditions for identities, verifies that the resulting comparisons satisfy the coherence conditions of pseudonaturality. $\square$

Below, we apply Theorem 14.10 concretely to three representative settings: exact readings, forgetting edges of a protocol, and base change of polynomial constraints.

**Corollary 14.10a (Constrained solution families under exact readings).**
Take an exact correspondence of Construction 14.4 and admissible rules $H$ described by equations, relations, domains, and fixed diagrams on typed components.
When evaluation is given by a finite expression of primitive readouts, the functor of Theorem 14.10 is an equivalence of categories for $H',E',V'$ obtained by transporting all primitive expressions along the same exact correspondence. This holds in all three schemes: copying, tensor, and polynomial.

**Proof.**
Send all carriers, operations, state maps, parameters, and witnesses—including raw records—by the conjugation of Construction 14.4, and take these as the maps $\theta_i$ on each type.
Define the admissibility conditions $Q_i'$ and domains of applicability $\Delta_r'$ independently from the corresponding primitive expressions.
Equations are preserved and reflected by conjugation, and relations and domains by images under isomorphisms.
In rule output formulas, intermediate $t^{-1}t$ factors cancel, giving $\theta F_r=F_r'\theta$.
The same calculation applies to all comparison morphisms and their relations, which pull back via the inverse correspondence.
Since endpoint transport is transport of the same components, we obtain natural isomorphisms $\kappa^\partial$, and the fixed diagram becomes $e_!d$.
Reindex the evaluation value object to define the value map $j$, and take $V'$ to be the subfunctor defined by the same formula.
Because primitive readout formulas satisfy $o_{e_!A}t=w_eo_A$ and operations are expressed by conjugation, all evaluation formulas are preserved and reflected.
Declaration restriction simply extracts remaining indices and therefore commutes with reindexing, while commutativity with base change follows from Theorem 14.2 and the comparison at the end of Proposition 14.6c.
For composition of state morphisms we have $(t_Ch_2t_B^{-1})(t_Bh_1t_A^{-1})=t_Ch_2h_1t_A^{-1}$, and for pairs of witnesses the correspondence is componentwise. Thus all conditions of Setting 14.9 and the equivalence conditions of Theorem 14.10 are satisfied. $\square$

**Construction 14.10b (Solution-family functor forgetting protocol edges).**
Take the free execution category $C$ of a finite graph and the free execution category $C_0$ of a subgraph obtained by selecting a subset of vertices and edges.
In the semantic category of diagrams carrying states at each vertex and observations into fixed value objects, let $F$ be the restriction functor along the inclusion $C_0\to C$.
Take the main component of a raw record to be $(A,B,(h_v),(x_v))$, where $h_v:A_v\to B_v$ are state maps and $x_v\in A_v$ are states (marks) retained as witnesses; at the raw-record stage, commutativity with edges is not yet imposed.
Also allow records to retain auxiliary records in the shape of finite trees as witnesses, with comparison morphisms preserving all of their components.

Define the admissible records $Q_*$ to be all records satisfying the Laws at both ends, the commutativity equations $h_wA_e=B_eh_v$ for all generating edges $e:v\to w$, and the observation-preservation equations $o_{B,v}h_v=o_{A,v}$.
Comparison morphisms are all structure isomorphisms at both ends that commute with $h$ and send the marks $x_v$ to the corresponding $x'_v$. When using a fixed diagram, include a specified subdiagram inside $C_0$ and its identifications in the record.

Include identity records and composition among the rules. The domain of applicability of composition requires that the intermediate diagrams coincide and that the marks of the next record satisfy $y_v=h_vx_v$, with output $(A,D,(k_vh_v),(x_v))$ and the pair of two-stage records as witness. Use $Q_*$ above independently of the image of generated candidates.
Define the target rules $H'$ on $C_0$ in the same way, and let $\theta_i$ be the map extracting the components remaining in $C_0$ for every type.
For a finite vertex set $J$ and subsets $V_v\subseteq O_v$ of observation values for each $v\in J$, set

```math
E=\prod_{v\in J}O_v,\quad V=\prod_{v\in J}V_v,\qquad
\widetilde v(A,B,h,x)=\bigl(o_{B,v}(h_vx_v)\bigr)_{v\in J}.
```

On the target side, take the product over $J_0=J\cap\mathop{\mathrm{Ob}}\nolimits C_0$, and let $j:E\to E'$ be the projection.
Then these data satisfy Setting 14.9 and yield a solution-family functor along a non-invertible reading.

**Proof.**
Since the preservation equations for the remaining edges are a subset of the original preservation equations, $\theta(Q_*)\subseteq Q'_*$ holds.
Identities and composition commute with component extraction via $(kh)_v=k_vh_v$, and the applicability condition $y_v=h_vx_v$ is preserved on the remaining vertices.
Commutative squares and mark-preservation equations for all comparison morphisms hold simply by extracting the remaining components, and endpoint comparisons are identities.
Writing $a_v,b_v$ for the source and target components of a comparison morphism, the equations $b_vh_v=h'_va_v$, $a_vx_v=x'_v$, and $o_{B',v}b_v=o_{B,v}$ imply $o_{B',v}h'_vx'_v=o_{B,v}h_vx_v$, so evaluation is invariant under comparison morphisms.
Restricting the primitive evaluation gives the $J_0$-components of the same tuple, yielding $j(V)\subseteq V'$.
Under composition we also have $o_{D,v}k_vh_vx_v=o_{B,v}h_vx_v$, so the evaluation condition is preserved under two-stage composition with compatible marks. Two-stage edge forgetting is two-stage restriction of indices, which coincides with direct restriction.

In native set models, the calculations above directly give the calculations of actual maps.
In the copying scheme, marks are treated as sections of the corresponding state components, using the same formulas on locally split presentations; gluing follows from naturality of all comparison morphisms, and base change is given by inverse image.
In the tensor scheme, edges and observations are linear maps, marks are distinguished elements, and base change is defined by $x_v\mapsto x_v\otimes1$ (for instance, the preservation equation transports to $(h_w\otimes1)(A_e\otimes1)=(B_e\otimes1)(h_v\otimes1)$).
In the polynomial scheme, marks and expressions are evaluated over all coefficient algebras, and ring morphisms act on coefficients.
Transport of Laws and primitive observations holds within the scope of each scheme in Theorem 14.2. When taking families over coefficients, $O_v,V_v$ are likewise taken to be subfunctors preserved by the same transport.
In every scheme, component extraction commutes with base change, and the same formulas hold on all comparison morphisms, fixed identifications, and evaluations. $\square$

**Construction 14.10c (Polynomial constraints and base change for ledgers).**
Take the finite free polynomial records with fixed coordinates from Definition 8.5, and set $H=H_{\mathrm{poly}}(R)$, $H'=H_{\mathrm{poly}}(R')$.
Define $\theta_i$ to be the map applying the ring morphism $b:R\to R'$ componentwise to all coefficients, matrices, inverse matrices, and parameters.
Give evaluation by a tuple of $k$-polynomials $(P_1,\ldots,P_m)$ in these fixed coordinates and retained parameters, set $E(R)=R^m$, let $V(R)$ be the subfunctor defined by $k$-polynomial equations and unit conditions, and set $j=b^m$.
These data also satisfy Setting 14.9.

**Proof.**
Each residual is a finite sum and product of coefficients, and $P(b\boldsymbol a)=b(P(\boldsymbol a))$ holds monomial by monomial.
Hence the condition that residuals vanish and the inverse equation $tg=1$ are preserved, sending $Q_i$ and domains of applicability into their targets.
Matrix multiplication, polynomial substitution, and witness tuples are transported by the same calculation.
Since both products of a comparison matrix and its inverse are sent to the identity matrix, all comparison morphisms and fixed identifications are carried over, and endpoint comparisons are the canonical coefficient comparisons.
Applying the same polynomial calculation to evaluation yields $\widetilde v'\theta=b^m\widetilde v$ and $j(V)\subseteq V'$.
Declaration restriction retains the relevant entries of coefficient arrays and therefore commutes with ring morphisms.
Note that the same calculation applies directly to finite free tensor records imposing multilinearity as well. $\square$

As a concrete example, let us verify base change for the ledger of Example 8.7.
The admissibility conditions on all coefficients $(a,b,c,d,r,s)$ are $ac+bd-1=0$ and $ar+bs=0$, which are preserved directly by any ring morphism.
In the family fixing the public quantity $p=(1,1)$ and the basis, we can write $i=(\lambda,1-\lambda)^{\mathsf T}$ and $j=(\mu,-\mu)^{\mathsf T}$.
Writing the ring morphism as $\beta:R\to R'$, taking evaluation to be $(\lambda,\mu)\in E(R)=R^2$, and taking the evaluation condition to be, for example, $V(R)=\{(0,\mu)\mid\mu\in R\}$ (where $\lambda=0$ is the condition that apply enters only the second component), base change transports all constrained solutions via $(\lambda,\mu)\mapsto(\beta(\lambda),\beta(\mu))$.
On the other hand, whether base change reflects conditions or induces an equivalence of solution families must be judged separately (Example 14.3 showed a case where base change creates a new isomorphism).

**Problem 14.11.**
Flat base changes for linear equations, finite conjunctions, and linear existential quantification can be judged by Proposition 14.16, and intersections and value maps of two domains under non-flat base changes by Theorem 14.13 and Proposition 14.15.
For domains of partial operations specified by general positive formulas, including disjunctions and nonlinear existential quantification, determine conditions under which theory pullback in the tensor scheme commutes with arbitrary base changes. Include cases where the carriers are finite locally free yet the quotient by the domain is not necessarily flat.

**Problem 14.12.**
For non-invertible view changes and edge forgetting in protocols, describe conditions—in terms of the primitive parameters of the admissible rules and fixed identifications—under which the solution-family functor of Theorem 14.10 is full, faithful, and essentially surjective.
Determine preservation of existence of solutions and recovery of all comparison morphisms separately.

## 14.6 Intersections and Value Maps of Linear Domains

In the tensor scheme, domains are treated as submodules, and the value maps on them are maintained separately.
Whether an intersection grows under base change and whether the original value map descends to the new domain can be judged by different exact sequences.

**Theorem 14.13 (Intersection increment for linear domains).**
Take a morphism of commutative rings $R\to S$, an $R$-module $M$, and submodules $U,V\subseteq M$.
Write $M_S=S\otimes_RM$, and let $U_S,V_S,(U\cap V)_S$ be the images in $M_S$ of the respective tensor products.
Then there is a natural isomorphism

```math
\frac{U_S\cap V_S}{(U\cap V)_S}
\cong
\mathop{\mathrm{coker}}\nolimits \!\left(
\mathop{\mathrm{Tor}}\nolimits _1^R(S,M/U\oplus M/V)
\longrightarrow
\mathop{\mathrm{Tor}}\nolimits _1^R(S,M/(U+V))
\right).
```

The morphism between Tor groups is induced by the difference of the two residue classes.
Consequently, the condition of "belonging to both domains" commutes with this base change if and only if this morphism is surjective.

**Proof.**
[The intersection-increment proposition in Appendix C](../appendix-c-homological-constructions/) constructs the connecting morphism of the short exact sequence
$0\to M/(U\cap V)\to M/U\oplus M/V\to M/(U+V)\to0$
and shows that its image coincides with the left-hand side.
Because we compute with images inside $M_S$ rather than identifying tensor products directly with submodules, cases where injectivity of inclusions is lost are also covered by this isomorphism. $\square$

**Example 14.14 (Distinguishing growth of intersection from nonzero Tor).**
Let $M=\mathbb Z^2$, $U=\mathbb Z(1,0)$, $V=\mathbb Z(1,2)$, and $S=\mathbb F_2$.
Over the integers $U\cap V=0$, whereas in $M_S=\mathbb F_2^2$ we have $U_S=V_S=\mathbb F_2(1,0)$, so the intersection increment is one-dimensional.
Indeed, $M/U\cong\mathbb Z$ and $M/V\cong\mathbb Z$ are free, while $M/(U+V)\cong\mathbb Z/2$, so the right-hand side of Theorem 14.13 is the cokernel of $0\to\mathbb F_2$.

On the other hand, let $M=\mathbb Z/2$, $U=V=0$, and $S=\mathbb F_2$. Then $\mathop{\mathrm{Tor}}\nolimits _1^{\mathbb Z}(S,M/(U+V))\cong\mathbb F_2$ is nonzero, yet the difference map from the two summands is surjective.
Both its cokernel and the intersection increment vanish.
What measures the change of intersection under a non-flat base change is precisely the cokernel of this specific morphism.

**Proposition 14.15 (Criterion for descent of partial-operation values).**
Take a linear partial operation $f:U\to N$ and an inclusion $i:U\hookrightarrow M$.
Setting the domain after base change to be $U_S=\mathrm{im}(1\otimes i)\subseteq M_S$, there exists a linear value map $\overline f:U_S\to N_S$ commuting with the original values if and only if

```math
(1\otimes f)(\mathrm{im}\partial_U)=0,
\qquad
\partial_U:\mathop{\mathrm{Tor}}\nolimits _1^R(S,M/U)\longrightarrow S\otimes_RU,
```

where $\partial_U$ is the connecting morphism of $0\to U\to M\to M/U\to0$.
When such a value map exists, it is unique and is given by $\overline f((1\otimes i)u)=(1\otimes f)u$.

**Proof.**
By the long exact sequence for tensor product, $\mathrm{im}\partial_U=\ker(1\otimes i)$.
A factorization through the surjection $S\otimes U\twoheadrightarrow U_S$ exists if and only if $1\otimes f$ annihilates its kernel, which is precisely the condition above.
Since the formula specifies values on a surjection, uniqueness also follows. $\square$

For instance, for $U=2\mathbb Z\subseteq M=\mathbb Z$, $f(2n)=n\in N=\mathbb Z$, and $S=\mathbb F_2$, we have $U_S=0$, whereas $1\otimes f:S\otimes U\to N_S$ is an isomorphism.
Hence the partial operation cannot be descended to this image domain while preserving its original values.
Conversely, taking the inclusion $f:U\hookrightarrow M$ itself as the value map annihilates this connecting image and therefore descends uniquely.

**Proposition 14.16 (Flat base change and construction of linear domains).**
If $S$ is flat over $R$, then kernels, images, and finite intersections of linear maps commute with base change, and the value map of Proposition 14.15 always exists.
Furthermore, any domain constructed on a finite direct product of modules from linear equations, finite conjunctions, and existential quantification over linear variables commutes with base change in the tensor scheme.
When the value map on it is given by restrictions and compositions of primitive linear maps, the values are also preserved under the same comparison.

**Proof.**
For a linear map $a:M\to N$, flatness preserves exactness of $0\to\ker a\to M\to\mathrm{im}\,a\to0$ and $0\to\mathrm{im}\,a\to N$.
Hence $S\otimes\ker a\cong\ker(1\otimes a)$ and $S\otimes\mathrm{im}\,a\cong\mathrm{im}(1\otimes a)$.
The intersection of two submodules is the diagonal image of the kernel of $U\oplus V\to M$, $(u,v)\mapsto u-v$, so preservation of kernels and images implies preservation of intersections. Induction extends this to finite intersections.
Moreover, the image of every $\partial_U$ is $0$, so the value-map criterion holds.

Solutions of linear equations are kernels, finite conjunctions are intersections inside the same ambient module, and existential quantification is the image of a coordinate projection of a solution submodule.
Iterating the commutativity of finite direct products with tensor products together with the preservation of kernels, images, and intersections proved above along the construction of the formula yields the assertion for domains.
Base change of primitive values commutes with composition by functoriality of tensor product, and restriction targets map into the same submodules, so value maps are preserved as well. $\square$

In Theorem 9.20 we required preservation and reflection of domains over a single coefficient ring. Here we have obtained criteria for sending those domains themselves to another coefficient ring.
Even for non-flat base changes, Theorem 14.13 applies to intersections and Proposition 14.15 to specified values. Disjunctions in general positive formulas and nonlinear domains of polynomial partial operations remain in Problem 14.11.

In the next [Chapter 15](../ch15-generated-comparisons/), we examine in detail the comparison of two transport paths obtained in this way, together with the reflection and lifting of conditions.
