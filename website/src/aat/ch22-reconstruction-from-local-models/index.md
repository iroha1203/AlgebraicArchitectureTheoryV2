---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 22: Reconstruction from Local Models"
heading: "Chapter 22: Reconstruction from Local Models"
eyebrow: "Part VII · Chapter 22"
abstract: "Independently defines local models as compatible families of all finite tables over primitive declarations and proves reconstruction theorems recovering all objects, morphisms, and primitive evaluations in native and coefficient semantic categories. Applying this to fixed parts, admissible rules, and evaluation conditions yields the relative reconstruction theorem simultaneously recovering constrained changes (Chapter 8) and all actual repairs (Chapter 11)."
description: "Reconstruction of native and coefficient semantic categories, constrained changes, and relative repairs from compatible families of primitive local tables in Algebraic Architecture Theory."
order: 127
llmsLabel: "AAT Ch. 22: Reconstruction from Local Models"
sourcePath: "docs/aat/algebraic_geometric_theory/part_7/chapter_22_reconstruction_from_local_models.md"
---

In Part VI, we investigated the conditions under which observations suffice for judgment and for selecting concrete repairs. In Part VII, we investigate how to assemble objects, all morphisms, and the entirety of solutions from readings, and further under what conditions they can be determined by finite information.
In this chapter, we independently define local models solely from primitive declarations and prove reconstruction theorems that assemble objects and all morphisms back into the original semantic category. We treat both the native semantic category and each of the coefficient schemes of Chapters 4, 7, 8, and 10 under their respective validity conditions.
Applying this construction to fixed parts, admissible rules, and evaluation conditions yields the relative reconstruction theorem (Theorem 22.5), which simultaneously recovers the constrained changes of Chapter 8 and all repairs of Chapter 11; this is the central result of the chapter.

## 22.1 Primitive Readings and Local Models

We first construct the category of local objects and local morphisms independently as compatible families of all finite tables, without assuming at all that they arise from existing global models.

**Construction 22.1 (All finite tables and primitive validity conditions).**
We use the small signature and Laws of Chapter 1, together with the native semantic category $\mathcal A_{\mathbb T}$ of Definition 2.2 and the morphisms of Equation (2.1).
As the data of a single local object, we take a carrier set $X_s$ for each sort and the following set $\Lambda_X$ of primitive items (the carriers may vary from object to object, but tables for a single object share the same carriers and names):

- For each total operation $f$ and each pair of input tuple and output, the graph membership $G_f(\boldsymbol x,y)\in\{0,1\}$.
- For each relation and each domain of a partial operation, membership for each tuple, as well as graph membership for each partial operation.
- For each quantity and constant declared in the signature, its value at each input.

We assign a table $a_F$ on every finite subset $F\subseteq\Lambda_X$ of the item set $\Lambda_X$, and impose the restriction condition $a_F|_{F'}=a_{F'}$ for every inclusion $F'\subseteq F$.
By this compatibility of restrictions, the value of each item is uniquely determined by the single-item table $a_{\{\lambda\}}$, and any finite table $a_F$ equals the restriction of these values.
On this compatible family, we impose the following three validity conditions using only the table values:

1. For each total operation $f$ and every input tuple $\boldsymbol x$, there exists a unique output $y$ satisfying $G_f(\boldsymbol x,y)=1$.
2. For each partial operation, an input belongs to its domain if and only if an output exists in its graph, and whenever an output exists it is unique (the graph is empty outside the domain).
3. The graph of a term is evaluated by finite composition from the graphs of variables, constants, and primitive operations. Relational formulas are evaluated from these evaluated values, membership tables, and finite conjunctions, disjunctions, and existential quantifications, and we require every Law to hold for all specified inputs. Here witnesses for existential quantifications are taken from the carrier of the corresponding sort.

Conditions 1–3 do not presuppose at all that the family arises from a global model; they are independent conditions stated directly in terms of table values alone.
Moreover, choices of witnesses for existential formulas are not included as additional data of an object.

Next, a morphism between two local objects $a_X,a_Y$ is defined as a compatible family of graph tables $G_h(x,y)$ in each sort.
We require this graph to have a total and unique output $y$ for every input $x$, to satisfy the commutation equations with each primitive operation and quantity, and to preserve relations and domains of partial operations in the forward direction (for general morphisms, we do not require backward reflection of relations or the existence of an inverse graph).
Composition of morphisms is defined by relational composition

**Equation (22.1)**

```math
G_{k h}(x,z)\iff
\exists y\ (G_h(x,y)\land G_k(y,z))
```

and the identity morphism is defined by the diagonal graph.
By totality and uniqueness of graphs, the composite is also total and unique, and the preservation conditions are preserved under composition.
We call the resulting category the category of local tables $\mathcal L_{\mathbb T}$.
Note that what forms a category here is "compatible families of all finite tables." Since a single finite table may fail to record intermediate values of composition, there is no need to regard the stage of a single finite table as a category.

Let $N:\mathcal A_{\mathbb T}\to\mathcal L_{\mathbb T}$ be the functor that evaluates each primitive item on an actual model to produce the corresponding compatible family of tables.
For morphisms as well, reading all graphs makes Equation (22.1) agree with the graph of the composite of actual maps, so $N$ is a functor.
Here we call injectivity of reading on morphisms **separation**, the fact that every compatible local morphism returns to a global morphism **extension**, and the fact that every local object returns to an actual model **object assembly**.
We prove all three as conclusions of Theorem 22.2 in the next section.

In problems involving fixed data, observations, or choice witnesses, we re-specify the category of objects itself in the corresponding form.
When a fixed subsignature $M_0$ is present, we use the semantic category $\mathcal A_{\mathbb T;M_0}$ of Definition 2.2, fix all of its components to the specified values in local tables as well, and require the corresponding components of local morphisms to be identities.
Observations are added to the signature as operations into fixed value sorts; designated states and choice witnesses are read in an extended signature as named constants, and comparison morphisms are required to preserve them.
Quantities and parameters are also added only insofar as the original problem retains them.
We distinguish between the category $\mathcal A_{\mathbb T}$ before adding these and the category with extended signature and fixed data after adding them.
On the other hand, settings involving algebraic structure on coefficients, supports, and local satisfaction in sheaves are specified separately in the coefficient version (Theorem 22.2a) in the next section.

## 22.2 Assembly of Objects and Morphisms

In this section, we construct an inverse functor (the assembly functor $\mathsf{Asm}$) to the reading functor $N$ of Construction 22.1, and prove that objects, all morphisms, and evaluations of primitive formulas are completely recovered both in the native semantic category and in each of the coefficient semantic categories of Chapters 4, 7, 8, and 10.

**Theorem 22.2 (Reconstruction from primitive local models).**
For the native semantic category $\mathcal A_{\mathbb T}$ of Construction 22.1, the reading functor $N:\mathcal A_{\mathbb T}\to\mathcal L_{\mathbb T}$ has a mutually inverse functor $\mathsf{Asm}$.
In particular, it recovers objects up to isomorphism and gives, for any fixed endpoints $A,B$, a bijection

**Equation (22.2)**

```math
\mathop{\mathrm{Hom}}\nolimits_{\mathcal A}(A,B)
\xrightarrow{\sim}
\mathop{\mathrm{Hom}}\nolimits_{\mathcal L}(NA,NB).
```

This correspondence preserves evaluations of primitive formulas, identities, composition, and restrictions of declarations.
When fragments of declarations are used, the same conclusion holds provided they form a filtered system as in Setting 13.1 covering the entire support and each stage retains the entire carrier of its declarations.
Furthermore, for the categories with fixed data and extended signatures at the end of Construction 22.1, the same conclusion holds with respect to their corresponding categories of local tables.

**Proof.**
First, from a local object $a=(a_F)_F\in\mathcal L_{\mathbb T}$, we assemble a model $\mathsf{Asm}(a)$.
From the compatible family of tables, we extract the value of each item $\lambda\in\Lambda_X$ as the single-item table $a(\lambda)=a_{\{\lambda\}}(\lambda)$.
For each total operation $f$, its value is defined as the unique $y$ satisfying $G_f(\boldsymbol x,y)=1$ guaranteed by Condition 1; for a partial operation, we use Condition 2 to define its output on its domain.
Relations and domains of partial operations are taken to be the membership tables themselves, and declared quantities and constants are taken to be the values recorded in the tables.

Next, we verify that evaluations of terms and relational formulas agree.
For term evaluation, the values agree on variables and constants, and at each step of composing operations, uniqueness of the primitive graph gives by structural induction that the value of a term under the assembled actual maps agrees with the value evaluated in the table.
For relational formulas as well, agreement on atomic formulas yields agreement inductively for conjunction, disjunction, and existential quantification.
Since existential quantification ranges over the same carrier, Condition 3 of Construction 22.1 implies that all Laws hold.
Thus we obtain an object $\mathsf{Asm}(a)\in\mathcal A_{\mathbb T}$.

Next, we assemble morphisms.
For a local morphism $G_h$, we define maps $h_s$ assigning to each $x$ the unique output $h_s(x)$.
Substituting into the preservation equations of a local morphism shows that this family of maps preserves all total operations, partial operations, relations, domains, and quantities, and hence defines a general semantic morphism (neither injectivity nor surjectivity is used here).
Two morphisms with the same reading have the same image at every $x$ and therefore coincide (separation), and any local morphism returns to an actual morphism by the procedure above (extension).
Since the only intermediate value satisfying $G_h(x,y)$ in Equation (22.1) is $y=h(x)$, $\mathsf{Asm}$ preserves composition and identities.

We check the round-trip composites.
Reading an actual model and reassembling it returns every primitive component identically.
Conversely, assembling a local table and reading it back returns every single-item table, and by compatibility returns every finite table.
Hence both composites are identity functors (if one uses presentations that rename carriers via isomorphisms, the same component maps give the round-trip natural isomorphisms).
Agreement of primitive formula evaluations has already been shown.
Restriction of declarations retains a subset of items and reads the same unique values, so it commutes with reconstruction.

When fragments of declarations are used, we extract the corresponding primitive components at a stage containing the full support of each declaration and each Law, and verify agreement of values at a common subsequent stage provided by filteredness; then the assembly of [Theorem 13.2](../ch13-fragments-and-globalization/) directly serves as the inverse functor.
When fixed components, additional constants, or observations are included, the same values and graphs are returned, so the corresponding fixing conditions and preservation equations are faithfully reflected. $\square$

Next, we extend the same primitive reconstruction to each of the coefficient semantic categories over a coefficient ring $R$ dealing with modules, tensors, sheaves, locally split copying, natural polynomials, and equational subfunctors.

**Theorem 22.2a (Coefficient primitive reconstruction).**
Between the category of local tables $\mathcal L_{\mathbb T,\sigma}(R)$ defined below and the corresponding coefficient semantic category defined in Chapters 4, 7, 8, and 10, there is an equivalence of categories given by the reading functor $N_\sigma$ and the assembly functor $\mathsf{Asm}_\sigma$.
Both functors recover all objects, all morphisms, and evaluations of primitive formulas, and are compatible with the unit comparisons and composition comparisons of the coefficient changes permitted in each scheme.
The same conclusion holds for restrictions of declarations that preserve supports and carrier conditions.
Note that when indexing over all $R$-algebras and all ring homomorphisms between them, the collections of tables are handled in one larger universe.

Common to all schemes below, a local object is a compatible family of all finite subtables of all primitive items specified below, where totality, uniqueness, and the validity conditions of each scheme are imposed on all graphs determined by single-item tables.
A local morphism is likewise a compatible family of all graphs, subject to the same structure-preservation equations as morphisms in the original scheme.
In none of these schemes is "lying in the image of reading of an existing semantic model" used in the definition.

**1. Tables and inverse construction for modules and tensors.**
On each carrier set $X_s$, we place graphs for addition, the zero element, and scalar action by each $r\in R$, and impose the module axioms as table conditions.
On operation graphs, we impose multilinearity in each variable and the specified tensor Laws; on morphisms, we impose preservation of addition, scalar action, and primitive operations.
In schemes where relations or domains are submodules, we also retain their membership, inclusions, and operations on domains.
In the finite locally free version of specified rank, we impose on the module determined by the tables the property that there exists a finite principal open cover $(D(f_i))_{i=1}^r$ of $\mathrm{Spec}\,R$ along which the localizations are finite free $R_{f_i}$-modules of the specified rank (the choice of frames or cover is not itself included in the object data).

In assembly, the unique values of addition and scalar action endow $X_s$ with an $R$-module $M_s$.
Because the values of an operation are multilinear, the universal construction of the tensor product—quotienting the free module by the relations for addition and scalar action—gives a unique linear map $[x_1,\ldots,x_d]\mapsto f(x_1,\ldots,x_d)$.
Morphisms likewise become $R$-linear maps by the same preservation equations.
Since all equations agree on pure tensors and their finite sums, the round-trip for objects, arbitrary linear morphisms, and composition follows.
Over a general scheme, we use tables of sections and restrictions on each open set and impose the module-sheaf and quasi-coherence conditions; the unique outputs commuting with restrictions return to linear morphisms of module sheaves, thereby recovering finite locally free carriers that are not globally free.

For a coefficient-change ring homomorphism $b:R\to R'$, on the local side we quotient the free $R'$-module generated by $X_s$ by the relations $[x+y]=[x]+[y]$, $[rx]=b(r)[x]$, and $[0]=0$, and extend operations multilinearly.
This is naturally isomorphic to $M_s\otimes_R R'$.
The comparison for a two-step coefficient change is given by $(m\otimes r')\otimes r''\mapsto m\otimes b'(r')r''$, and a three-step change reduces to the same product, so compatibility of unit and composition comparisons holds.
When submodule inclusions are preserved as domains, we use flat coefficient morphisms as in Setting 10.1.
In schemes such as split inclusions where inclusions are preserved under every coefficient change, arbitrary ring homomorphisms may be used.

**2. Tables and inverse construction for sheaves and locally split copying.**
For each test $R$-algebra $S$, we place a carrier $X_s(S)$, and for each ring homomorphism $S\to T$, a graph of transport, imposing the identity and composition equations.
For every finite principal open cover $(D(f_i))_i$, we impose on the tables that the diagram

```math
X_s(S)\longrightarrow\prod_iX_s(S_{f_i})
\rightrightarrows\prod_{i,j}X_s(S_{f_if_j})
```

be an equalizer, expressed as existence and uniqueness of compatible sections.
Relations and domains are subtables preserved forward under transport whose membership can be checked locally on covers.
Operation graphs commute with transport and have a unique output on the specified domain for each $S$.
This recovers sheaves and subsheaves on the affine base, which extend uniquely to general test schemes as compatible sections.
Natural graphs of morphisms return by the same construction to morphisms of sheaves.

Interpretation of Laws uses the same local logic as Definition 4.1.
That is, atomic formulas are equality and membership in subsheaves, conjunction is simultaneous satisfaction, disjunction is satisfaction of one of the disjuncts on each piece after passing to a cover, and existential quantification is existence of a witness by local sections after passing to a cover.
Proceeding by induction on this syntax from agreement on primitive formulas, all interpreted subsheaves agree, and hence inclusions of Laws are both preserved and reflected.
For example, on $R=k\times k$, a section whose two components choose $0$ and $1$ separately satisfies $x=0\lor x=1$ locally (we do not require a single equality to hold over the entire global section).

In the copying scheme, we further impose the property that over some Zariski cover of $\mathop{\mathrm{Spec}}\nolimits R$, the tables of the entire structure—including operations, relations, and domains—can be identified with the constant realization of a native structure (choices of cover, presentation, and identification are not added to the record).
Here we require the entire structure to split simultaneously, rather than splitting infinitely many declarations individually.
This gives the locally split objects of Definition 4.1, and objects that do not split globally are still recovered from their sections and restrictions.
On morphisms, we impose only naturality and preservation of all structure, without requiring a morphism to become a single native map over the same cover that splits both endpoints.

Writing a morphism in a split presentation as $e_x\mapsto\sum_y a_{xy}e_y$, the coefficients have finite support for each input $x$, and the preservation conditions for copying and deleting are

**Equation (22.3)**

```math
\sum_y a_{xy}=1,\qquad a_{xy}^2=a_{xy},\qquad
a_{xy}a_{xz}=0\quad(y\ne z).
```

The inverse correspondence is the sheaf morphism that chooses output $y$ on each clopen piece $D(a_{xy})$, and the coefficients of a composite are $c_{xz}=\sum_y a_{xy}b_{yz}$ (which is always well-defined since finite support makes the sum finite).
This recovers all morphisms (the entire $\mathrm{Hom}$), whereas ordinary set maps are recovered only in the case of a connected nonzero ring.
For a ring homomorphism $R\to R'$, restricting the tables to all $R'$-algebras pulls back splitting covers and sends idempotents to their images, so the round-trip commutes with coefficient change on the tables of each test object.
Unit and composition comparisons are likewise compatible by the same formulas for restricting indices.

**3. Natural polynomials over all algebras and equational subfunctors.**
We retain finite locally free modules $M_s$ via the module tables above, and take the graphs of operations on $M_s\otimes_R S$ for each $R$-algebra $S$ as tables natural with respect to all ring homomorphisms.
In a free presentation $S^m\to S^n$, applying the operation to the generic element $(x_1,\ldots,x_m)$ of the polynomial ring $P=R[x_1,\ldots,x_m]$ yields a tuple of polynomials $p=(p_1,\ldots,p_n)\in P^n$.
By naturality along the evaluation homomorphism $P\to S$ for any input, the value at that input equals the evaluation of $p$, and conversely re-evaluating at the generic element recovers $p$ itself; hence polynomials and natural graphs uniquely reconstruct each other.
A specified degree bound is imposed as the vanishing of higher-degree coefficients.
Furthermore, in schemes that restrict state comparisons to linear maps, we impose preservation of addition and scalar action on morphism graphs, rather than enlarging the class of morphisms to arbitrary polynomial maps.

Under a change of frames with input and output basis changes $C_i,C_o$, the polynomial transforms as $p'(x)=C_o^{-1}p(C_ix)$.
The coefficients of an operation of degree at most $d$ form a compatible section of the module $F\otimes_R\bigoplus_{j=0}^d\mathop{\mathrm{Sym}}\nolimits^j(E^\vee)$, so by module descent (Theorem 10.3 of Chapter 10) we glue these coefficients and glue arbitrary linear comparisons as module homomorphisms.
Because preservation equations are equalities of maps, they are preserved under gluing.
Since frames are not included in the object data, the original finite locally free objects and all comparison morphisms are recovered as they are.

Subcarriers defined by equations in Laws or domains are handled in the same way.
For a primitive ideal $I\subseteq R[x_1,\ldots,x_m]$, we use the membership table of the subfunctor $X_I(S)=\{a\in S^m\mid q(a)=0\ (q\in I)\}$.
To reconstruct a natural graph $F:X_I\to X_J$, we use the universal tuple $\bar x$ in the quotient ring $A=R[x]/I$ and set $\bar p=F_A(\bar x)$.
Since any $a\in X_I(S)$ determines a unique evaluation homomorphism $\mathrm{ev}_a:A\to S$, naturality gives $F_S(a)=\mathrm{ev}_a(\bar p)$.
Therefore, ring homomorphisms $R[y]/J\to R[x]/I,\ y_j\mapsto\bar p_j$ and natural graphs $F$ reconstruct each other, with composition corresponding to substitution in quotient rings.
What is uniquely determined here is the class $\bar p_j$ in the quotient ring, not a representative in the ambient polynomial ring.
When ambient operations, linear comparisons, or parameters are included in the original record, all of their graphs are retained separately.
Moreover, we clearly distinguish between imposing only the existence of a representative of specified degree and retaining a specified ambient polynomial itself.
For a finite locally free ambient carrier, we use $\mathop{\mathrm{Sym}}\nolimits_R(M^\vee)/I$ and glue this construction over trivializing charts as a morphism of sheaves of algebras.
Under a ring homomorphism $R\to R'$, we have $(R[x]/I)\otimes_R R'\cong R'[x]/I'$ carrying the same universal tuple, yielding naturality of reconstruction over all ring homomorphisms.

As a concrete example, in the `Busy` state of Example 8.15 we use the quotient ring $A_{\mathrm{Busy}}=R[B,C,z]/(\mu(1-\rho)(z-C))$.
If we retain the primitive parameters $\delta,\mu,\rho$, the ambient operations, and the factorization into the subcarrier, then the `apply`-preservation equation on the universal tuple together with evaluation at $(B,C,z,u)=(0,0,0,1)$ reconstructs $\mu\delta(1-\rho)=0$ as a necessary and sufficient condition.
Imposing further the unit conditions $\delta,\mu\in R^\times$ yields $\rho=1$.
On the other hand, we do not attempt to infer forgotten ambient coefficients solely from graphs on the subcarrier.

**Completion of the proof.**
In each of the schemes above, membership tables are preserved and reflected by reconstruction under fixed coefficients, and are preserved forward as subfunctors under ring homomorphisms (for example, the equation $2x=0$ at $x=1$ is false in $\mathbb Z$ and true in $\mathbb F_2$, so membership bits need not be regarded as natural maps into the constant set $\{0,1\}$).
In every scheme, both composites of assembly from primitive graphs and reading return all original tables.
This gives an inverse construction that preserves and reflects the validity conditions of each scheme and all morphisms (the entire $\mathrm{Hom}$), proving the claimed equivalence of categories. $\square$

**Total categories with theory interpretations.**
In a total category where both theories and models vary, morphisms of the local total category are pairs $(u,G_h)$ retaining the theory interpretation $u$ as an explicit component.
Here $G_h$ is the graph of a structural morphism $l\to u^{*,\mathrm{loc}}l'$, where the local pullback $u^{*,\mathrm{loc}}l'$ is defined by evaluating the terms, relations, and domains translated by $u$ in the tables.
Structural induction gives $\mathsf{Asm}(u^{*,\mathrm{loc}}l')\cong u^*\mathsf{Asm}(l')$, and since the unit, composition, and coefficient-change comparisons of Chapter 7 act on the same primitive components, they are compatible with this isomorphism as well.
Composition of morphisms is recovered from composition of theory components and pullback/composition of state components, preserving both the theory and state equations of comparisons.
Note that we do not claim that the theory interpretation $u$ itself can be reconstructed solely from state evaluation values.
Indeed, the interpretations $f\mapsto f^n$ of a unary operation all produce the same graph on a one-element model.
Recovering translated models and state morphisms under an explicitly retained $u$ gives the correspondence of all morphisms in the total category.

Next, we observe that the same reconstruction principle works directly for complete records equipped with structure, Laws, contexts, geometric presentations, and realizations.

**Example 22.2b (Reconstruction of complete geometric records).**
Consider records that jointly retain structure, Laws, and a chosen geometric presentation and reading over them.
Here "complete" means omitting none of the primitive components of each layer listed in the table below.
We specify the sets, types, and maps of each entry independently, and take as objects those satisfying the equations for action, composition, and restriction.

| Layer | Primitive components of objects | Primitive components and preservation conditions of morphisms |
| --- | --- | --- |
| Base and Atoms | Source types and basepoints, normalization maps, extraction predicates, Atom types | Source maps, bijections of Atoms, commutation with normalization and preservation of extraction |
| Structure | Finite Atom families, their composition relations, object formation, operation types, endpoints, and actions on Atoms | Object maps and operation maps; preservation of endpoints, composition relations, and Atom actions |
| Laws and quantities | Law indices, left/right-hand terms and evaluations, detectors, quantity types and values, signatures | Correspondence of indices and signatures; preservation of evaluations, detection, and quantities |
| Contexts | Contexts and their morphisms, identities, composition, restrictions, rings of observables and readouts | Context functors, ring isomorphisms of observables, commutation with restrictions and readouts |
| Geometric presentation | Covers and overlaps, coefficient rings, raw coordinates (coordinates prior to taking quotients), local data, relation indices and polynomials on each chart, restriction polynomials | Correspondence of covers and overlaps, coefficient ring homomorphisms, raw comparison in one of the schemes below |
| Realization | Supports, axes, and observables in each context, reading predicates, actions of context morphisms | Component comparisons, preservation of readings, naturality with respect to all specified context morphisms |

Finiteness of a finite Atom family is imposed on that family itself as obtained from all tables.
Contexts satisfy the identity and associativity laws, restrictions satisfy contravariant composition, and the Atom actions of operations preserve identities and composition.
Laws are evaluated at all specified inputs, and chart relations are vanishing conditions for the specified polynomials.
The two restrictions to an overlap give the same values on the overlap, and on triple overlaps the composites of restrictions agree.
These equations and the specified cover conditions are imposed directly on each primitive table.

There are two schemes for raw comparison.
One fixes the raw presentation after transport along coefficients and contexts by strict equality.
The other retains bijections of raw coordinates, local data, and relation indices, and imposes commutation equations for polynomial evaluation, relations, and restrictions under the coefficient map and variable correspondence; in the latter scheme, we also retain the specified bijections and inverse graphs in the realization components (though source maps, structure-object maps, and coefficient-ring maps need not be invertible).
In either scheme, composition of morphisms is defined componentwise.
When an identification of invariants is used only as an existential condition, the choice of identification is not added to the morphism data, and is kept as an existential condition.

Reconstruction from all finite tables proceeds bottom-up from the lower layers.
First we recover all graphs of the base, Atoms, and structure; next we recover Law evaluations, contexts, and ring operations; and from finitely many variables and coefficients we recover the raw polynomials.
Since the same substitution of coefficients and variables preserves relations and restrictions, the quotient rings of charts and the ring homomorphisms between them are recovered, and in schemes using gluing along specified overlaps, the geometric presentation is assembled from those same restrictions.
Finally we recover supports, axes, readings, and all component comparisons.
In this order, the conditions of each layer become equalities and memberships of already-recovered primitive values, so the induction of Theorem 22.2 applies, while Theorem 22.2a applies to coefficient carriers and sheaves.
Components requiring bijections are recovered from two-sided inverse equations, and general components return as general maps, so all objects of the chosen raw scheme and all structure-preserving morphisms—including non-invertible components—are recovered.
Even when identification of local morphisms is defined as a quotient forgetting choices of auxiliary presentations, the same equivalence relation of equality of main components is used on both sides and is preserved by composition, so the same correspondence descends to the quotient.

**Example 22.3 (Readback of lenses and protocols).**
For a total lens, we recover the graphs of `get` and `put` and evaluate the three laws `GetPut`, `PutGet`, and `PutPut` on the primitive tables.
Because the objects and morphisms of lenses independently defined in Chapter 2 are precisely this entire body of data, all morphisms (the entire $\mathrm{Hom}$) are also recovered by the same equations.
Given a base view $v_0$, the correspondences $x\mapsto(\mathop{\mathrm{get}}\nolimits x,\mathop{\mathrm{put}}\nolimits(x,v_0))$ and $(v,c)\mapsto\mathop{\mathrm{put}}\nolimits(c,v)$ are mutually inverse, decomposing the state space into the product of the view space and the base fiber (the round-trips follow immediately by substituting into the three laws).
However, reading this entire base fiber is different from reading finitely many state samples.

For a protocol, on the other hand, we recover the state map $X_e$ of each generating edge $e:v\to w$ and the state observations.
The commutation equations $h_wX_e=Y_eh_v$ and $o_v^Yh_v=o_v^X$ satisfied by a local morphism $h_v$ extend to all paths by induction on path length.
Therefore, the original state diagram and all natural transformations—including non-invertible adapters—are recovered.

## 22.3 Relative Reconstruction of Constrained Changes and All Repairs

We now apply the reconstruction theorems established so far to change problems equipped with fixed parts, admissible rules, evaluation conditions, and input families.
This shows that the entirety of constrained changes of Chapter 8 and all actual repairs of Chapter 11 are completely recovered from primitive local readings.

**Setting 22.4 (Reading the primitive support of a problem).**
The input family $\mathcal U$ itself is also specified from carriers, parameters, actual operations, and their primitive conditions, and all of its conditions are evaluated in local tables.
The local input family is defined independently from its tables and validity conditions, and applying Theorem 22.2 or its coefficient version Theorem 22.2a to this input family yields the reading and reconstruction of the base.

Over this, we take the admissible rules $H$, fixed part $K_{\mathrm{fix}}$, fixed diagram $d$, input realization functor $a:\mathcal U\to\mathcal M$, evaluation target $E$, and subfunctor $V\hookrightarrow E$ of Chapter 8.
For these, we read the following data as primitive items:

- Specify the types of admissible records, parameters, domains of application, interpretations of rules, and comparison conditions as named primitive data, equations, and diagrams, and add all sorts, operation terms, domains, coefficients, witnesses, and fixed identifications needed to read each condition to the items of Construction 22.1. When general set-valued primitive maps are used in rules, their input types and entire evaluation graphs are also included in the primitive declarations.
- Specify the object components and morphism components $a(\tau)$ of the input realization functor $a$ via primitive data and their equations, and read all graphs and identity/composition equations so as to define the functor $a^{\mathrm{loc}}$ on local inputs directly in terms of tables.
- Read the transports $E(\tau),V(\tau)$ of Construction 20.5, coefficient transports, and Equation (20.2a) similarly as primitive data. When rules also vary with the input, retain the record transports $T_\tau$, endpoint comparisons $\beta_{\tau,c}$, and their comparisons as well.
- The codomain $E$ of evaluation retains the same value set at each input, and the evaluation map and membership in the subfunctor $V$ are read by the same primitive formulas. Even for general admissibility and evaluation conditions, it suffices to include the entirety of their graphs, memberships, and transports; there is no need to restrict to conditions expressed by polynomials. Note that reading under fixed coefficients preserves and reflects membership, while under ring homomorphisms it uses the specified forward preservation.

A local candidate record is defined independently as taking tables of carriers, edges, translations of operation terms, parameters, and witnesses that satisfy the corresponding primitive admissibility conditions on the tables.
For the identification of the fixed diagram, we retain the graphs of the map and its inverse map together with the equations stating that both composites are identities, and impose the local morphism preservation conditions on both graphs so that relations and domains are preserved in both directions (we do not replace this with the weaker information that the fixed parts belong to the same isomorphism class).
Even when infinitely many conditions are involved, the overall reading is assumed to cover the finite support of every formula.

**Theorem 22.5 (Relative reconstruction of constrained changes and all repairs).**
Specify the primitive data of Setting 22.4 in the native scheme of Theorem 22.2, or in any of the tensor, sheaf, Zariski locally split copying, or natural polynomial schemes defined in Theorem 22.2a.
Using the coefficient morphisms and interpretation of Laws defined for that scheme, reading constructs a comparison of families of all solutions

**Equation (22.4)**

```math
\mathcal F\longrightarrow\mathcal F^{\mathrm{loc}},
\qquad
\mathcal F^\partial_{a,H,V}
 \xrightarrow{\sim}
\mathcal F^{\mathrm{loc},\partial}_{Na,H^{\mathrm{loc}},V}.
```

This comparison is an equivalence of categories over the reading of the base, recovering all candidate objects, non-invertible semantic changes, all comparison morphisms, fixed identifications, and evaluation values.

The same construction applies to all completions of a fixed diagram.
Moreover, the groupoid of all actual repairs constructed from Setting 11.1 is recovered by composing with the comparison to the native regular-action model of Proposition 11.5a, preserving permitted scopes, forbidden edges, and all re-identifications of actual repairs.
It also commutes with comparisons for coefficient changes, context restrictions preserving supports, and inclusions of permitted scopes.

**Proof: Preservation and reflection of admissible records and evaluation.**
For a candidate $c$, we read each primitive component to form the local record $N_Hc$; conversely, from a local record $c_{\mathrm{loc}}$ we recover the unique value of each graph to form the actual candidate record $\mathsf{Asm}_Hc_{\mathrm{loc}}$.
Because each application of an admissible rule retains input tuples, domain memberships, and values of interpretation graphs, induction on finite syntax trees shows that evaluation agrees before and after reconstruction.
Generators and relations of comparison morphisms likewise return to the same actual maps and composition equations.

Since the admissibility condition $Q_*$ evaluates its independent primitive conditions on the same tables,

**Equation (22.5)**

```math
c\in\mathop{\mathrm{Adm}}\nolimits_H
 \iff N_Hc\in\mathop{\mathrm{Adm}}\nolimits_{H^{\mathrm{loc}}},
\qquad
\widetilde v^{\mathrm{loc}}(N_Hc,N\alpha)
 =\widetilde v(c,\alpha)
```

holds. Here the first equivalence is derived from the agreement of evaluated values, without using in the definition that a candidate lies in the image of generating rules.
Fixing conditions and membership in $V$ are likewise determined by the same primitive formulas and values, and are therefore preserved and reflected.
A comparison between any two records is read as the totality of component maps satisfying endpoint isomorphisms, parameter and witness correspondences, and commutation equations with state maps.
Applying the recovery of all morphisms from Theorem 22.2 to each component recovers the totality of comparison morphisms (the entire $\mathrm{Hom}$).
In coefficient schemes, we use the correspondence of all morphisms from Theorem 22.2a, and read back existential and disjunctive conditions of sheaves as local satisfaction over the same covers.

**Proof: Endpoint fibers and fixed diagrams.**
We send an object $(c,\alpha,e)$ with fixed endpoints to $(N_Hc,N\alpha,e)$.
The conditions satisfied by a morphism $\gamma$ are

**Equation (22.6)**

```math
\alpha'\partial\gamma=\alpha,\qquad e'=e.
```

By functoriality this equation holds on the local side, and conversely if it holds on the local side then separation of primitive morphisms implies it holds after reconstruction.
Assembling the components $c,\alpha,\alpha^{-1}$ of a local object simultaneously produces an object satisfying all admissibility conditions, endpoint identifications, and evaluation conditions.
Hence objects and all comparison morphisms are recovered, and the round-trip laws at the primitive level directly yield the round-trip laws on fibers.
When using presentations that rename carriers, it suffices to insert the round-trip natural isomorphisms into Equation (22.6), and Equation (22.5) guarantees invariance of evaluation under those natural isomorphisms.

For diagram completions, we read each vertex, generating edge, and relation of the diagram shape $J$, and send a completion $(D:J\to\mathcal A,\ \alpha:D|_{K_{\mathrm{fix}}}\cong d)$ to $(ND,N\alpha)$.
When we assemble all edges of a local diagram, the identity and composition relations are reflected by separation of morphisms, so an actual functor $D$ is reconstructed.
For comparison morphisms as well, all natural isomorphisms $\beta$ satisfying $\alpha'\beta|_{K_{\mathrm{fix}}}=\alpha$ are recovered.
If one uses another presentation $d'$ of the fixed target with a specified comparison $\lambda:Nd\cong d'$, one simply takes $(ND,\lambda N\alpha)$ as the image of an object, obtaining the correspondence of all morphisms while preserving the fixed identification.

When endpoints cannot be strictified inside the original admissible records, we read the tuple $(c,b,\theta:\Phi_H(c)\cong b)$ of [Construction 8.8](../ch08-constrained-changes-and-completions/) component by component.
Then evaluation is $\widehat v(c,b,\theta,\alpha)=\widetilde v(c,\alpha\partial\theta)$, and the comparison condition $\delta\theta=\theta'\Phi_H(\gamma)$ returns to the same equation.
Strictification retains the record $c$ and its witnesses and sends an actual change $h$ to $h\alpha^{-1}$ when the domain is fixed, or to $\alpha h$ when the codomain is fixed; since this operation and readback use the same composition formulas, they commute.

**Proof: The entire input family and all actual repairs.**
Next, letting the input $u\in\mathcal U$ vary as well and reading all components of Construction 20.5 yields a functor $\mathcal F\to\mathcal F^{\mathrm{loc}}$ over the reading of the base.
The graphs of $a(\tau),E(\tau)$ retained in Setting 22.4 determine the same transport over local input morphisms, and Equation (20.2a) returns to the same equality of evaluation values.
Since the condition $\alpha'\partial\gamma=a(\tau)\alpha$ over a base morphism $\tau:u\to u'$ is also read back, not only each fiber but also the transports linking them and all comparison morphisms are recovered.
When the admissible rules vary with the input, the equations of Construction 20.5 including $T_\tau,\beta_{\tau,c}$ are recovered in the same way.
Because the round-trip for all objects and all morphisms agrees over input morphisms as well, we obtain an equivalence of categories over the reading of the base.
Moreover, by the coefficient comparisons of Theorem 22.2a and the commutation of primitive evaluation, composition, and inverses, unit comparisons and composition comparisons of coefficient changes are preserved.
Since context restrictions preserving supports retain the corresponding identical items, the comparison likewise commutes with restrictions preserving the carrier conditions of the scheme.
Thus Equation (22.4) is an equivalence of categories for the family of all solutions.

Finally, we verify the application to actual repairs.
Here we use the concrete comparisons of Theorem 11.5 and Proposition 11.5a.
From the actual input of Setting 11.1, the projection kernels $A_v$ are obtained as the actual automorphisms sent to identities by projection, and the kernel transports $\rho_e$ and defects $\delta_f$ are obtained from the unique actual factorizations of that setting.
By Theorem 11.5, actual edges $L_e=\iota(h_e)\widetilde L_e$ and projection-kernel coordinates $h_e$ recover each other, and actual re-identifications recover $b_v$.
Thus actual repairs in the original tower are equivalent as a category to the action groupoid for the same groups, transports, and defects satisfying the action conditions

**Equation (22.7)**

```math
h'=h+d^0b,\quad b|_P=0,\quad
(d^0b)_e=0\ (e\in\mathsf E\setminus S).
```

Proposition 11.5a primitively constructs a native model with regular action of these projection kernels and admissible rules $H_S$; we apply the reading of Theorem 22.2 to it and compose with the reconstruction of constrained changes proved above.

When using a presentation with general fixed identifications in this model, we retain the record $t$ of Proposition 11.5a and read $h^B=h+d^0t$, $\alpha=-t|_P$, and $h^B_e=(d^0t)_e$ on forbidden edges.
Recovering $h=h^B-d^0t$ and $b=\gamma-t'+t$ from a comparison $\gamma=t'+b-t$ faithfully recovers Equation (22.7).
In the regular projection-kernel action model of the same proposition, evaluating edges at zero yields $h_e$ and evaluating equivariant comparisons at zero yields $b_v$.
The inverses are $x\mapsto\rho_ex+h_e$ and $x\mapsto x+b_v$, which also gives a comparison between the family of constrained changes from an empty active domain and all actual repairs.
Thus local readings, the family of all solutions of Chapter 8, and the actual repairs of Chapter 11 are all linked by the same reconstruction.
Since inclusions of permitted scopes preserve the same primitive components, they commute with this entire comparison as well. $\square$

From the recovery of all solutions by Theorem 22.5, non-emptiness of each fiber, isomorphism classes, and natural sections treated in Chapter 20 can be transported along the same comparison.
Furthermore, if known information and queries are retained as primitive items, the comparison preserves the output relations of Chapter 21, and when numerical coordinates are fixed, their values are also primitive items, yielding even the correspondence of evaluated correction values.

**Example 22.6 (Returning to the two concrete problems of the monograph).**
First, in the split ledger example, we read the entire graphs of $p,i,j$ and each state map.
Extracting coefficients on the generic element and standard basis recovers the matrix presentations $p=(a,b)$, $i=(c,d)^{\mathsf T}$, and $j=(r,s)^{\mathsf T}$.
The operation-preservation conditions return to $ac+bd=1,\ ar+bs=0$, and all comparison morphisms become all invertible matrices commuting with these three maps.
Specifying a fixed basis and $p=(1,1)$ recovers all candidates $i=(\lambda,1-\lambda)^{\mathsf T}$, $j=(\mu,-\mu)^{\mathsf T}$ of Example 8.7.
The unknown coefficients $\lambda,\mu$, which could not be read from public-value observations alone in Chapter 20, remain completely inside this primitive reading.
In Example 8.15 with phases as well, reading the full domain and Law of `Busy` and the full graph of `finish` recovers $\mu\delta(1-\rho)=0$ by the same substitution, and under the evaluation conditions $\delta,\mu\in R^\times$ recovers $\rho=1$ and the entire `Busy` carrier $R^3$.

Second, in the finite affine network example, we read back every actual edge as $L_e(x)=M_ex+t_e+h_e$.
The correction coordinates $(u,h,z,w)$ of Chapter 21 satisfy the same Equation (21.8) on the two faces, giving all solutions of Chapter 11 that retain both local public values and the internal kernel $h$.
Even in a presentation where an edge is subdivided by an internal vertex, all translations at the new vertex are retained, so all repairs including the factor $\mathop{\mathrm{Pair}}\nolimits(A)$ are recovered.
Quantification over all morphisms (the entire $\mathrm{Hom}$) clearly differs from coarse readings that retain only a single representative or isomorphism class.

---

By reading the entirety of primitive items, we were able to recover objects and all morphisms, and the entirety of changes and repairs while preserving fixing conditions and evaluations. In the next chapter, we investigate which outputs among these are determined by a single finite reading, and under what conditions reconstruction can be executed as a finite algorithm.

[Previous Chapter: Repair and Observation](../ch21-repair-and-observation/) ·
[Overview](../) · [Common Notation](../notation/) ·
[Next Chapter: Finite Determination and Minimal Realizations](../ch23-finite-determination/)
