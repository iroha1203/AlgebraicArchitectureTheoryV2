---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 2: Semantic Objects and Morphisms — AAT Monograph"
heading: "Chapter 2: Semantic Objects and Morphisms"
eyebrow: "Part I · Chapter 2"
abstract: "Constructs the category of structures and the semantic category of Law-satisfying models, proves pullback along theory interpretations and extension of preservation to all finite operation words, and proves exact recovery of independent categories of lenses and protocols."
description: "Chapter 2 of the SHIGURE monograph on Algebraic Architecture Theory: structure-preserving morphisms, semantic categories, theory pullback, operation-word preservation, and exact recovery of lenses and protocols."
order: 104
llmsLabel: "AAT Ch. 2: Semantic Objects and Morphisms (EN)"
sourcePath: "docs/aat/algebraic_geometric_theory/part_1/chapter_2_models_and_morphisms.md"
---

For the signatures and Laws specified in Chapter 1, this chapter gives semantics satisfying the Laws as models and represents changes between models as concrete structure-preserving morphisms. The conditions imposed on a morphism are determined by how state maps transport operations, relations, and domains. We first construct the category of structures and the semantic category from these conditions, then prove the pullback functor induced by theory interpretations and the extension of preservation to all operation words. Finally, for independently defined categories of lenses and protocols, we prove that both their objects and all their morphisms are recovered without loss or excess from the common language of this chapter.

## 2.1 Structures with States, Operations, and Relations

Before imposing Laws, we construct the category of structures—the interpretation data of a signature—together with structure-preserving morphisms between them.

**Definition 2.1 (Structure-Preserving Morphism).**
A *structure* of signature $\Sigma$ is interpretation data as in [Definition 1.2](../ch01-atoms-laws-theories/). A **structure-preserving morphism** $h:A\to B$ between two structures $A,B$ is a family of maps $h_s:X_s(A)\to X_s(B)$ indexed by sorts satisfying, for every total operation $f$, relation $r$, and partial operation $p$:

**Equation (2.1)**

```math
\begin{aligned}
h_t(f_A(\boldsymbol a))&=f_B(h_{\boldsymbol s}(\boldsymbol a)),\\
\boldsymbol a\in r_A&\ \Longrightarrow\
  h_{\boldsymbol s}(\boldsymbol a)\in r_B,\\
\boldsymbol a\in D_p^A&\ \Longrightarrow\
  h_{\boldsymbol s}(\boldsymbol a)\in D_p^B,\\
h_t(p_A(\boldsymbol a))&=p_B(h_{\boldsymbol s}(\boldsymbol a))
  \quad(\boldsymbol a\in D_p^A).
\end{aligned}
```

For quantities $q$, we impose the same commutativity as the first equation. Moreover, when the domain of a partial operation is represented by inclusion operations from another sort, commutativity of the map on that sort with the inclusion operations is also included in the first equation. Equality of two morphisms is defined by equality of their component maps on every sort.

Identity morphisms are the identity maps on each sort, and composition is defined componentwise by $(k\circ h)_s=k_s\circ h_s$. Let us verify that these again satisfy Equation (2.1). For a partial operation $p$, given $\boldsymbol a\in D_p^A$, $h$ sends it into $D_p^B$ and then $k$ sends it into $D_p^C$; on that input,

```math
k_t h_t p_A
  =k_t p_B h_{\boldsymbol s}
  =p_C k_{\boldsymbol s}h_{\boldsymbol s}.
```

The conditions for total operations, quantities, and relations are likewise preserved under composition. Because unit and associativity laws hold componentwise, we obtain the category $\mathrm{Str}_\Sigma$ of structures of signature $\Sigma$ and structure-preserving morphisms.

Note that injectivity or surjectivity is not required of structure-preserving morphisms. An isomorphism is a morphism admitting an inverse that also satisfies Equation (2.1) in the reverse direction. For signatures containing general relations or partial operations, being an isomorphism requires not only that every component map be bijective, but also that the inverse maps preserve relations and domains.

## 2.2 Models Satisfying Laws and Observations

Next we impose satisfaction of mandatory Laws on structures to define the category of models (the semantic category). Satisfaction of Laws is a condition imposed solely on objects; the morphism conditions remain Equation (2.1). We also formalize semantic categories with a fixed interpretation of a subsignature, and categories of models equipped with observations.

**Definition 2.2 (Semantic Category).**
A **model** of a theory $\mathbb T$ is a structure of its signature that satisfies all mandatory Laws of $\mathbb T$. The full subcategory of $\mathrm{Str}_\Sigma$ whose objects are the models of $\mathbb T$ and whose morphisms are all structure-preserving morphisms between them is called the **semantic category** and denoted $\mathcal A_{\mathbb T}$. Satisfaction of Laws is an object condition, while the morphism condition is Equation (2.1).

**Semantic category with fixed data.** Suppose a subsignature $\Sigma_0\subseteq\Sigma$ is closed under the input/output sorts of its operations and relations as well as the domain/graph declarations of its partial operations, and fix a $\Sigma_0$-structure $M_0$. We write $\mathcal A_{\mathbb T;M_0}$ for the category whose objects are $\mathbb T$-models satisfying $A|_{\Sigma_0}=M_0$ and whose morphisms are structure-preserving morphisms whose component on every sort of $\Sigma_0$ is the identity map. Since identities and composites are also identities on the fixed components, this is a subcategory of $\mathcal A_{\mathbb T}$; however, because it excludes morphisms moving the fixed sorts, it is in general not a full subcategory. For instance, a fixed view corresponds to placing a single sort in $\Sigma_0$, and a fixed coefficient ring corresponds to placing the ring sort and all ring operations in $\Sigma_0$.

**Models with observations.** Given a fixed sort $s$ and value set $O$, a *model with observation* is a pair $(A,o_A:X_s(A)\to O)$. Morphisms between them are required to satisfy, in addition to the structure-preserving conditions, the observation-preservation condition

**Equation (2.2)**

```math
o_B\circ h_s=o_A.
```

When multiple observations are present, the same condition is imposed on each component. These conditions are also preserved by identities and composition. If one wishes to include the observation itself inside the signature, one fixes the carrier of the value sort to $O$, declares the observation operation, and restricts the $O$-component of morphisms to the identity; this is an instance of a semantic category with fixed structure $M_0=O$.

Note that equality of states $a=a'$, existence of a structure-preserving morphism $h:A\to B$, and agreement of observation values $o_A(a)=o_A(a')$ are distinct conditions. For example, on a two-point set with a constant observation, the observation values always agree while the two states remain distinct.

Adding mandatory Laws to the same signature makes the forgetful functor between model categories fully faithful:

**Proposition 2.3 (Forgetful Functor for Additional Laws).**
Over the same signature, suppose a theory $\mathbb T'$ is obtained by adding further mandatory Laws to those of $\mathbb T$. Then the forgetful functor reading the underlying structure unchanged,

**Equation (2.3)**

```math
\mathcal A_{\mathbb T'}\longrightarrow\mathcal A_{\mathbb T},
```

is fully faithful.

**Proof.**
Every model of $\mathbb T'$ satisfies all mandatory Laws of $\mathbb T$, so the forgetful functor is well-defined on objects. Morphisms between two objects in either category are families of component maps satisfying Equation (2.1) for the same signature, so the $\mathrm{Hom}$-sets coincide identically. Since identities and composition also coincide, the functor is fully faithful. $\square$

For example, consider the identity translation from the theory of a single unary operation $f$ with no Laws to the theory obtained by adding the idempotence Law $f(f(x))=f(x)$. The forgetful functor goes from models with an idempotent operation to models with an arbitrary operation. The swap operation on a two-point set is a model of the latter, but since $f^2=\mathrm{id}\ne f$, it is not a model of the former.

## 2.3 Structure-Preserving Morphisms and Theory Interpretations

In this section we show that a syntactic theory interpretation $u:\mathbb T\to\mathbb T'$ as defined in Chapter 1 induces a contravariant pullback functor $u^*:\mathcal A_{\mathbb T'}\to\mathcal A_{\mathbb T}$ between model categories. We further construct the total category $\mathcal A_{\mathrm{tot}}$ bundling all theories and their models together.

**Theorem 2.4 (Satisfaction Preservation and Pullback along Theory Interpretations).**
From a theory interpretation $u:\mathbb T\to\mathbb T'$ as in [Definition 1.9](../ch01-atoms-laws-theories/), one constructs a functor

**Equation (2.4)**

```math
u^*:\mathcal A_{\mathbb T'}\longrightarrow\mathcal A_{\mathbb T}.
```

For any $\mathbb T'$-model $B$, the carriers of the pullback model $u^*B$ are $X_s(u^*B)=X_{u(s)}(B)$. For any term $t$, positive formula $\varphi$, and well-typed assignment $\gamma$, the definedness and value of $t$ before and after translation coincide, and satisfaction of positive formulas satisfies

**Equation (2.5)**

```math
u^*B\models\varphi(\gamma)
\quad\Longleftrightarrow\quad
B\models u\varphi(\gamma).
```

Moreover, with respect to identity and composition of interpretations, $\mathrm{id}^*=\mathrm{Id}$ and $(v\circ u)^*=u^*\circ v^*$.

**Construction and Proof.**
**1. Construction of the structure $u^*B$.**
Set the carrier of each sort $s$ to $X_s(u^*B):=X_{u(s)}(B)$.
- For each total operation or quantity $f$, define its interpretation by evaluating the translated term $\tau_f$ in $B$. By the totality derivation $\top\vdash\mathrm{Def}_{\tau_f}$ carried by the interpretation and soundness ([Proposition A.1](../appendix-a-positive-logic/)), a unique output value is defined for every input.
- For each relation $r$, define its interpretation as $\{\boldsymbol b\mid B\models\varphi_r(\boldsymbol b)\}$.
- For each partial operation $p$, define its domain as $\{\boldsymbol b\mid B\models\delta_p(\boldsymbol b)\}$ and evaluate $\tau_p$ on it. By soundness of the derivation $\delta_p\dashv\vdash\mathrm{Def}_{\tau_p}$, this domain coincides exactly with the set of inputs at which $\tau_p$ can be evaluated.

**2. Agreement of term evaluation and positive formula satisfaction.**
Starting from variables, we perform induction on the syntax tree of a term $t$.
For an operation application $e(t_1,\ldots,t_m)$, by Definition 1.9 the translated term is a binding expression evaluating all arguments first. By the induction hypothesis, definedness and values of all arguments agree on both sides, so if any argument is undefined, both sides are undefined. When all arguments are defined, the resulting tuple is passed to $\tau_e$. For a total operation or quantity, this evaluation is by definition the operation in $u^*B$; for a partial operation, soundness of $\delta_p\dashv\vdash\mathrm{Def}_{\tau_p}$ gives agreement of definedness and values.
For an existing binding expression, bind the agreeing value of the first term to the bound variable and apply the induction hypothesis to the body. This proves agreement of definedness and values for all terms.

Next we perform structural induction on positive formulas $\varphi$. For atomic formulas, equivalence follows from agreement of term evaluation and the definitions of relations, domains, and graphs. For conjunction, disjunction, and existential quantification, using the same components and the same witnesses on both sides yields Equation (2.5).

**3. Satisfaction of mandatory Laws.**
Take any mandatory Law $\iota_\ell\vdash\chi_\ell$ of $\mathbb T$. Because $u$ carries a derivation of the translated Law $u\iota_\ell\vdash u\chi_\ell$, by soundness this translated Law holds in $B$. Applying both directions of Equation (2.5) to the input formula $\iota_\ell$ and the conclusion formula $\chi_\ell$, it follows that $u^*B$ satisfies $\ell$. Hence $u^*B$ satisfies all mandatory Laws of $\mathbb T$.

**4. Pullback of morphisms.**
For a morphism $k:B\to C$ in $\mathcal A_{\mathbb T'}$, define its component maps by $(u^*k)_s:=k_{u(s)}$. Commutativity with total operations and quantities follows from [Theorem 1.8](../ch01-atoms-laws-theories/) applied to the translated terms $\tau_f$. Domains of partial operations are defined by positive formulas $\delta_p$ and hence preserved by the same theorem, which also transports the evaluated values of $\tau_p$ on those inputs. Translated relations $\varphi_r$ are likewise preserved by preservation of positive formulas. Thus $u^*k:u^*B\to u^*C$ is a structure-preserving morphism.
Steps 3 and 4 above prove **object satisfaction** from derivations of translated Laws and **morphism preservation** from preservation of positive formulas, respectively.

**5. Functoriality and compatibility with identities and composition.**
Because $u^*$ simply extracts components of morphisms, it preserves identities and composition. For identity and composition of theory interpretations, the carriers of pullbacks are the exact same sort carriers. The operations of $(v\circ u)^*$ yield the same partial maps as those of $u^*\circ v^*$ by the agreement of term translation and evaluation just proved, and relations and domains yield the same subsets by Equation (2.5). The identity interpretation keeps primitive operations, relations, and domains unchanged. Component maps of morphisms also match identically. In this chapter, where structures are described by extensional sets and maps, these comparisons are given as strict equalities (if alternative isomorphic carrier presentations are chosen, the same comparisons read as natural isomorphisms with identity components). Triple composition comparisons likewise match as equalities on identical carriers, structures, and component maps.

**6. Independence of representatives.**
Finally, two translations equivalent in the sense of Definition 1.9 define the same value graphs, relations, and domains by soundness. Hence the pullback functor $u^*$ is uniquely determined independently of the choice of representatives. $\square$

The following corollary states a syntactic sufficient condition for a pair of theory interpretations to induce an equivalence of categories.

**Corollary 2.4a (Equivalence from Inverse Interpretations).**
If two interpretations $u:\mathbb T\to\mathbb T'$ and $v:\mathbb T'\to\mathbb T$ are mutually inverse modulo Laws (i.e., isomorphisms in $\mathbf{Th}$), then $u^*,v^*$ are mutually inverse functors.

More generally, suppose that for **both** $(\mathbb H,c)=(\mathbb T,v\circ u)$ and $(\mathbb H,c)=(\mathbb T',u\circ v)$, the following data and derivations are given: for each sort $s$, terms $\alpha_s(x:s):c(s)$ and $\beta_s(y:c(s)):s$ with derivations of totality in $\mathbb H$, together with derivations of $\beta_s(\alpha_s(x))=x$ and $\alpha_s(\beta_s(y))=y$ for all inputs; and, writing $\alpha_{\boldsymbol s}(\boldsymbol x):=(\alpha_{s_i}(x_i))_i$, derivations for every total operation or quantity $f$, relation $r$, and partial operation $p$ of the sequents (with each sequent in the input context of the original operation or relation, and premise $\top$ on equational lines):

```math
\begin{aligned}
\alpha_t(f(\boldsymbol x))
 &=\tau_f^c(\alpha_{\boldsymbol s}(\boldsymbol x)),\\
r(\boldsymbol x)
 &\dashv\vdash c(r)(\alpha_{\boldsymbol s}(\boldsymbol x)),\\
D_p(\boldsymbol x)
 &\dashv\vdash\delta_p^c(\alpha_{\boldsymbol s}(\boldsymbol x)),\\
D_p(\boldsymbol x)
 &\vdash\alpha_t(p(\boldsymbol x))
   =\tau_p^c(\alpha_{\boldsymbol s}(\boldsymbol x)),
\end{aligned}
```

where $\tau_f^c,\tau_p^c,\delta_p^c,c(r)$ are the translation data of $c$. Then evaluating $\alpha$ constructs natural isomorphisms $\mathrm{Id}\cong u^*v^*$ and $\mathrm{Id}\cong v^*u^*$, yielding an equivalence of categories $\mathcal A_{\mathbb T}\simeq\mathcal A_{\mathbb T'}$.

**Proof.**
The first part follows immediately from the identity and composition comparisons in Theorem 2.4.

For the second part, given $(\mathbb H,c)$ and any $\mathbb H$-model $A$, evaluate $\alpha_s,\beta_s$ in $A$ to obtain a family of maps $\alpha_A:A\to c^*A$ and its componentwise inverse $\beta_A$. By the assumed derivations and soundness (Proposition A.1), $\alpha_A$ commutes with operations and both preserves and reflects relations and domains. Writing any input of $c^*A$ as $\alpha_A(\boldsymbol a)$, reflection of relations and domains implies that $\beta_A$ also preserves them. Applying $\beta_A$ to both sides of the operation commutativity equations gives commutativity for $\beta_A$, and the same argument holds for partial operations on reflected domains. Hence $\beta_A$ is also a structure-preserving morphism, so $\alpha_A$ is an isomorphism.

For naturality, applying preservation of terms from Theorem 1.8 to any morphism $h:A\to B$ gives $(c^*h)_s\circ\alpha_{A,s}=\alpha_{B,s}\circ h_s$. Thus $\alpha$ defines a natural isomorphism $\mathrm{Id}\Rightarrow c^*$. Applying this construction to $(\mathbb T,v\circ u)$ and $(\mathbb T',u\circ v)$ and using $(v\circ u)^*=u^*\circ v^*$ and $(u\circ v)^*=v^*\circ u^*$ from Theorem 2.4 shows that $u^*$ and $v^*$ are quasi-inverse functors. $\square$

**When using another translation language.**
Even when one specifies a translation language other than positive formulas together with a class of morphisms preserving those formulas, the construction of the pullback functor consists of the same two steps:
1. First, prove by structural induction that definedness/evaluation of operation terms and satisfaction of each logical connective agree before and after translation; combining this with soundness of derivations of translated Laws shows that pullbacks of objects are models.
2. Next, show that morphisms in the chosen class preserve translated relations and domains and commute with translated term values; this shows that componentwise pullback yields structure-preserving morphisms, with identities and composition preserved componentwise. If target morphisms are restricted to a further subclass, verify that pullbacks remain in that subclass.

For example, in a language extended with negation and universal quantification, one may choose structure-preserving morphisms that are bijective on every sort and both preserve and reflect atomic relations and domains. In this class, equality is reflected by injectivity, and graph relations are preserved and reflected by operation commutativity and domain reflection. Negation inducts from equivalence of truth values, while existential and universal quantification induct from bijective correspondence of elements, so truth values of all translated formulas agree. On object pullbacks, both sides of a quantifier range over the same sort carrier and negation acts on the same truth values. Therefore, supplying sound derivations of translated Laws in this extended language allows the same two-step proof to apply verbatim, and pulled-back morphisms remain bijective and preserve/reflect atomic relations and domains.

As a framework allowing theories and their models to vary simultaneously, we construct the total category as follows.

**Construction 2.5 (Total Category with Theory Change).**
Take the objects of the total category $\mathcal A_{\mathrm{tot}}$ to be pairs $(\mathbb T,A)$ of a theory and a model, and define morphisms by

**Equation (2.6)**

```math
(u,h):(\mathbb T,A)\longrightarrow(\mathbb T',B),
\qquad
u:\mathbb T\to\mathbb T',\quad h:A\to u^*B.
```

Identity morphisms are $(\mathrm{id},\mathrm{id})$, and composition is defined by

**Equation (2.7)**

```math
(v,k)\circ(u,h)=(v\circ u,\ u^*k\circ h).
```

The codomain of the state component on the right matches because $u^*(v^*C)=(v\circ u)^*C$ by Theorem 2.4. For any three composable morphisms $(u,h),(v,k),(w,j)$, either parenthesization yields $u^*v^*j\circ u^*k\circ h$ for the state component. Unit laws likewise follow from Theorem 2.4 and componentwise unit laws, so $\mathcal A_{\mathrm{tot}}$ is a category.

The projection functor $\pi:\mathcal A_{\mathrm{tot}}\to\mathbf{Th}$ sends $(u,h)$ to $u$. The fiber over a theory $\mathbb T$ (the subcategory with objects $(\mathbb T,A)$ and morphisms whose theory component is $\mathrm{id}_{\mathbb T}$) coincides identically with the semantic category $\mathcal A_{\mathbb T}$. We write $\mathcal A_{\mathbb T}^{\simeq}$ for the maximal subgroupoid of $\mathcal A_{\mathbb T}$ retaining only isomorphisms. We use this groupoid when studying moduli of objects, and the full semantic category $\mathcal A_{\mathbb T}$ when studying changes and their composition.

## 2.4 Extension of Preservation to All Operation Words

Structure-preserving conditions on primitive operations extend automatically to arbitrary finite operation words formed by chaining operations. In this section we prove domain, value, and observation preservation laws for finite operation words, including partial operations.

A *finite operation word* $w=e_m\cdots e_1:s\rightsquigarrow t$ is a finite sequence of named unary operations with matching input and output sorts, possibly including partial operations. The empty word represents the identity map. The domain of a composite word $we$ consists of states where $e$ is defined and its result lies in the domain of $w$; appending an operation $e$ on the left gives $\mathrm{Dom}_A(ew)=\{a\in\mathrm{Dom}_A(w)\mid w_A(a)\in D_e^A\}$ (where for a total operation $e$, $D_e^A$ denotes the entire input carrier). For finite compositions of multi-argument operations, one uses the typed terms of Chapter 1 directly.

**Theorem 2.6 (Preservation of All Operation Words).**
Let $h:A\to B$ be a structure-preserving morphism over the same signature, equipped with observations satisfying Equation (2.2) at each target sort. Then for every finite operation word $w:s\rightsquigarrow t$:

**Equation (2.8)**

```math
\begin{aligned}
h_s(\mathrm{Dom}_A(w))&\subseteq\mathrm{Dom}_B(w),\\
h_t(w_A(a))&=w_B(h_s(a)),\\
o_{B,t}(w_B(h_s(a)))&=o_{A,t}(w_A(a))
\quad(a\in\mathrm{Dom}_A(w)).
\end{aligned}
```

Moreover, if $h$ reflects the domain of every primitive partial operation, i.e.,

**Equation (2.9)**

```math
\boldsymbol a\in D_p^A
\quad\Longleftrightarrow\quad
h_{\boldsymbol s}(\boldsymbol a)\in D_p^B,
```

then $\mathrm{Dom}_A(w)=h_s^{-1}(\mathrm{Dom}_B(w))$ holds for every finite operation word $w$.

Furthermore, for a theory interpretation $u:\mathbb T\to\mathbb T'$ and a morphism $h:A\to u^*B$, replacing the operation word and domain on the $B$ side by $u(w)_B$ and $\mathrm{Dom}_B(u(w))$, and assuming $o_{B,u(t)}\circ h_t=o_{A,t}$ for the observation $o_{B,u(t)}:X_{u(t)}(B)\to O_t$ at each target sort $t$, yields the exact same conclusions. When domain reflection is assumed, Equation (2.9) is imposed between $A$ and $u^*B$.

**Proof.**
Here $u(w)$ denotes the term obtained by viewing the unary operation word $w$ as a one-variable term $w(x)$ and translating it via Definition 1.9; in the target it is evaluated as a term containing binding expressions.
We prove Equation (2.8) by induction on the length of $w$.
For the empty word, the domain is the entire state carrier, the value equation is $h_s(a)=h_s(a)$, and the observation equation is the assumed Equation (2.2).
Now consider $ew$, applying a primitive operation $e$ after $w$. If $a\in\mathrm{Dom}_A(ew)$, then $a\in\mathrm{Dom}_A(w)$ and $w_A(a)\in D_e^A$. By the induction hypothesis, $w_B(h_s(a))$ is defined and equals $h(w_A(a))$. If $e$ is partial, the third line of Equation (2.1) places this value in $D_e^B$; if $e$ is total, it applies directly. Hence $h_s(a)\in\mathrm{Dom}_B(ew)$, and operation commutativity in Equation (2.1) yields agreement of the composite values. Applying Equation (2.2) to the observation at the target sort gives the third line of Equation (2.8).

Next we prove the reverse inclusion under domain reflection (Equation (2.9)). Suppose $e_B(w_B(h_s(a)))$ is defined. In particular $w_B(h_s(a))$ is defined, so by the induction hypothesis $a\in\mathrm{Dom}_A(w)$. Then by the value agreement already proved, $h(w_A(a))=w_B(h_s(a))\in D_e^B$, so domain reflection for primitive partial operations (Equation (2.9)) yields $w_A(a)\in D_e^A$. Hence $a\in\mathrm{Dom}_A(ew)$, and the domain of the composite word is reflected.

For the translated version, apply the proof just given to $h:A\to u^*B$, and replace $w_{u^*B}$ and its domain by $u(w)_B$ and $\mathrm{Dom}_B(u(w))$ using agreement of term evaluation from Theorem 2.4. $\square$

**Example 2.7 (Non-Invertible Morphisms and Domain Enlargement).**
Equip the two-point set $A=\{0,1\}$ and the singleton $B=\{*\}$ with the identity operation and a constant observation. The unique map $A\to B$ is a non-injective structure-preserving morphism preserving observations of all operation words. Conversely, an inclusion from the singleton into the two-point set is a non-surjective structure-preserving morphism for the same operation and observation.

As a partial-operation example, take structures $A,B$ on the same singleton carrier with $D_p^A=\varnothing$, $D_p^B=\{*\}$, and $p_B(*)=*$. The identity carrier map is a structure-preserving morphism, yet $p$ is defined in $B$ and undefined in $A$. Thus the domain inclusion of Equation (2.8) holds while the reverse inclusion of Equation (2.9) fails.

## 2.5 Construction and Recovery from Independent Semantics

In this section we define two representative concrete design structures—lenses and protocols—as independent categories, and prove that they are strictly isomorphic to the semantic categories built in the common language of Chapters 1 and 2 (recovering not only all objects but also all morphisms without loss or excess).

### Lenses

**Definition 2.8 (Category of Total Lenses).**
A *total lens* $L$ consists of sets $S_L,V_L$ and maps $g_L:S_L\to V_L$, $p_L:S_L\times V_L\to S_L$ satisfying the three lens laws of Equation (1.7). A morphism $L\to M$ between two lenses is a pair of maps $h:S_L\to S_M$ and $k:V_L\to V_M$ satisfying

**Equation (2.10)**

```math
g_Mh=kg_L,\qquad
h(p_L(a,v))=p_M(h(a),k(v)).
```

Identities and composition are defined componentwise on the two maps. Since both commutativity equations of Equation (2.10) are preserved under composition, this defines a category $\mathbf{Lens}$.

**Theorem 2.9 (Recovery of All Lens Objects and Morphisms).**
Let $\mathbb T_{\mathrm{lens}}$ be the theory of Example 1.6 consisting of two sorts, operations `get` and `put`, and the three laws. Interpreting each lens by its carriers and two operations yields an isomorphism of categories

**Equation (2.11)**

```math
\mathbf{Lens}\ \cong\ \mathcal A_{\mathbb T_{\mathrm{lens}}}.
```

Moreover, when the view set $V$ is fixed and the view component of morphisms is restricted to the identity map, the same isomorphism of categories holds with the right-hand side replaced by the semantic category $\mathcal A_{\mathbb T_{\mathrm{lens}};V}$ of Definition 2.2.

**Proof.**
To a total lens $L$, assign carrier $S_L$ to the state sort, $V_L$ to the view sort, and $g_L,p_L$ to the operations `get` and `put`. Evaluating the three Laws of $\mathbb T_{\mathrm{lens}}$ at all inputs reproduces precisely the three lens laws of Equation (1.7). Conversely, extracting the two carriers and two operations from a model in $\mathcal A_{\mathbb T_{\mathrm{lens}}}$ yields a total lens by satisfaction of the Laws. These two constructions are mutually inverse on carriers and maps.

For morphisms, the structure-preserving conditions (Equation (2.1)) for `get` and `put` on a pair of maps $(h,k)$ coincide verbatim with Equation (2.10). Hence every lens morphism defines a structure-preserving morphism, and conversely the two sort components of any structure-preserving morphism recover a unique lens morphism. Since there are no extra components or conditions, morphisms correspond bijectively. Identities and composition are determined componentwise on both sides and therefore coincide. The fixed-view case is verified identically. $\square$

Whenever a base view element can be chosen, the state space of a lens decomposes as a Cartesian product, and all morphisms admit a clean normal form.

**Proposition 2.10 (Product Presentation via a Base View and Normal Form of Morphisms).**
Choose a base view $v_0\in V_L$ in a total lens $L$, and set $C_L:=g_L^{-1}(v_0)$. Then the two maps

**Equation (2.12)**

```math
\begin{aligned}
\theta_L:S_L&\longrightarrow V_L\times C_L,
&a&\longmapsto(g_L(a),p_L(a,v_0)),\\
\theta_L^{-1}:V_L\times C_L&\longrightarrow S_L,
&(v,c)&\longmapsto p_L(c,v)
\end{aligned}
```

are mutually inverse, and under this identification `get` becomes the first projection while `put` becomes $((v,c),w)\mapsto(w,c)$. Furthermore, choosing a base view $w_0\in V_M$ independently in another lens $M$ gives a bijection on all morphisms

**Equation (2.13)**

```math
\mathrm{Hom}_{\mathbf{Lens}}(L,M)
\ \cong\
\mathrm{Map}(V_L,V_M)\times\mathrm{Map}(C_L,C_M),
```

where the normal form of the state map corresponding to $(k,r)$ is $\theta_Mh\theta_L^{-1}(v,c)=(k(v),r(c))$.

**Proof.**
First, by the second law of Equation (1.7), $g_L(p_L(a,v_0))=v_0$, so $p_L(a,v_0)\in C_L$ and $\theta_L$ is well-defined. Using the three laws of Equation (1.7), for any $a\in S_L$, $v\in V_L$, and $c\in C_L$ (so $g_L(c)=v_0$),

```math
\begin{aligned}
p_L(p_L(a,v_0),g_L(a))&=p_L(a,g_L(a))=a,\\
g_L(p_L(c,v))&=v,\\
p_L(p_L(c,v),v_0)&=p_L(c,v_0)=c
\quad(c\in C_L),
\end{aligned}
```

so $\theta_L$ and $\theta_L^{-1}$ are mutually inverse. The same computation yields $\theta_L(p_L(a,w))=(w,\theta_L(a)_2)$.

Next we prove the normal form of morphisms. From a lens morphism $(h,k):L\to M$, define $r:C_L\to C_M$ by $r(c):=p_M(h(c),w_0)$. By the second law of Equation (1.7), $g_M(r(c))=w_0$, so $r(c)\in C_M$. For any $a=p_L(c,v)\in S_L$, using `get` and `put` commutativity in Equation (2.10),

```math
\begin{aligned}
g_M(h(a))&=k(v),\\
p_M(h(a),w_0)&=p_M(p_M(h(c),k(v)),w_0)\\
&=p_M(h(c),w_0)=r(c),
\end{aligned}
```

giving the normal form $\theta_Mh\theta_L^{-1}(v,c)=(k(v),r(c))$.

Conversely, for any pair $(k,r)\in\mathrm{Map}(V_L,V_M)\times\mathrm{Map}(C_L,C_M)$, pulling back $(v,c)\mapsto(k(v),r(c))$ along $\theta_L,\theta_M$ defines $h=\theta_M^{-1}\circ(k\times r)\circ\theta_L$, which preserves both the first projection and updating the first coordinate, hence defines a lens morphism. These two constructions are mutually inverse; identities correspond to pairs of identity maps, and composition corresponds to $(k',r')\circ(k,r)=(k'k,r'r)$. Note that base views may be chosen independently for each object; $k(v_0)=w_0$ is not required. $\square$

This proposition applies to lenses with a chosen base view. When the view set is empty, existence of the map `get` forces the state set to be empty as well, which is still handled directly by Theorem 2.9.

Note that a map preserving only `get` need not preserve `put`. Indeed, on the product lens with $V=C=\{0,1\}$, setting $h(v,c)=(v,v)$ and $k=\mathrm{id}$ satisfies $gh=g$, yet $h(p((0,0),1))=(1,1)$ while $p(h(0,0),1)=(1,0)$. Thus preservation of `put` does not follow from preservation of reading alone.

### Protocols

**Definition 2.11 (Protocols over an Execution Category).**
Fix a small category $\mathcal E$ and an observation functor $O:\mathcal E\to\mathbf{Set}$. A **protocol** is a pair consisting of a functor $X:\mathcal E\to\mathbf{Set}$ and a natural transformation $o:X\Rightarrow O$. For an object $s\in\mathcal E$, the set $X(s)$ is the state space at that stage, and for a morphism $e:s\to t$, the map $X(e)$ represents execution. A morphism $(X,o)\to(Y,o')$ between two protocols is a natural transformation $h:X\Rightarrow Y$ satisfying $o'h=o$. The resulting category is denoted $\mathbf{Prot}(\mathcal E,O)$.

To represent this structure via the signatures and Laws of Chapter 1, we declare:
- A state sort for each object $s\in\mathcal E$, and a total operation $T_e$ for each morphism $e:s\to t$.
- An observation sort for each object $s$, an observation-side operation for each morphism $e$, and an observation operation $o_s$.

We fix the interpretation of the observation sorts and observation-side operations to $O(s)$ and $O(e)$ in advance (retaining those symbols in the equations below), and fix the observation-sort components of morphisms to the identity. On state operations and observations, we impose the mandatory Laws

**Equation (2.14)**

```math
T_{\mathrm{id}_s}(a)=a,\qquad
T_{f\circ e}(a)=T_f(T_e(a)),\qquad
o_t(T_e(a))=O(e)(o_s(a)).
```

Let $\mathbb T_{\mathrm{prot}(\mathcal E)}$ denote the theory formed by this signature and these Laws. Defining the subsignature structure $M_0^O$ on observation sorts and observation-side operations from $O$, we set $\mathcal A_{\mathrm{prot}(\mathcal E,O)}:=\mathcal A_{\mathbb T_{\mathrm{prot}(\mathcal E)};M_0^O}$ in the notation of Definition 2.2.

**Theorem 2.12 (Recovery of Protocol Objects, All Morphisms, and Generating Paths).**
Interpreting into the declarations above and reading back yields an isomorphism of categories

**Equation (2.15)**

```math
\mathbf{Prot}(\mathcal E,O)
\ \cong\
\mathcal A_{\mathrm{prot}(\mathcal E,O)}.
```

Moreover, if $\mathcal E$ is the quotient of the path category of a directed graph by a specified set of path equations, then the exact same category is recovered using only the operations for generating edges, the path-equation Laws, and observation commutativity on generating edges.

**Proof.**
To a protocol $(X,o)$, assign carriers $X(s)$, operations $X(e)$, and observations $o_s$. The first two equations of Equation (2.14) are the unit and composition laws of the functor $X$, and the third is precisely naturality of $o$. Conversely, extracting carriers, $T_e$, and $o_s$ from a model yields a functor and natural observation by satisfaction of these Laws.

By Equation (2.1), the state components $h_s$ of a structure-preserving morphism satisfy $h_tT_e=T'_eh_s$ and $o'_sh_s=o_s$, which is precisely the condition for an observation-preserving natural transformation. Because the components on fixed observation sorts are identities, there is no extra choice. Thus the constructions on objects and all morphisms are mutually inverse and preserve identities and composition.

Next consider the presentation by generating edges. Evaluate each path as the composite of the operations of its edges, and each empty path as the identity map. Specified path equations yield equal maps by the Laws. Because pre- and post-composing equal maps with the same map preserves equality, this evaluation is constant on the path congruence generated by the specified path equations, uniquely determining a functor on the quotient category $\mathcal E$. Naturality of observations and commutativity of morphisms extend to all paths by induction on path length, appending one edge at a time starting from the empty path. Conversely, restricting the action of all paths to generating edges recovers the initial data, so mutual recovery holds for the generating-edge presentation as well. $\square$

**Example 2.13 (Observation Preservation from Generating Edges to Composite Paths).**
Let $\mathcal E$ be the path category of the directed graph with vertices $0,1,2$ and two edges $e:0\to1$ and $f:1\to2$. At each vertex $i$, set $X(i)=\mathbb Z^2$ and $Y(i)=O(i)=\mathbb Z$, with edge actions

```math
\begin{aligned}
X(e)(a,b)&=(a+1,b),&X(f)(a,b)&=(2a,b+1),\\
Y(e)(a)&=O(e)(a)=a+1,&Y(f)(a)&=O(f)(a)=2a.
\end{aligned}
```

Taking empty paths to identities and general paths to composites of edge actions defines three functors $X,Y,O$. Set observations $o_i^X(a,b)=a$, $o_i^Y(a)=a$, and candidate morphism $h_i:X(i)\to Y(i)$ by $h_i(a,b)=a$. Checking generating edges gives $h_1X(e)(a,b)=a+1=Y(e)h_0(a,b)$ for $e$ and $h_2X(f)(a,b)=2a=Y(f)h_1(a,b)$ for $f$. The same computation proves naturality of $o^X$, while $o^Y$ is the identity and hence natural; also $o_i^Yh_i=o_i^X$ at every vertex.

On the length-2 composite path $fe$, we have $X(fe)(a,b)=(2a+2,b+1)$ and $Y(fe)(a)=O(fe)(a)=2a+2$, so

```math
o_2^Y\bigl(Y(fe)(h_0(a,b))\bigr)
 =2a+2
 =o_2^X\bigl(X(fe)(a,b)\bigr).
```

Since the paths of this graph are exhausted by empty paths, the two generating edges $e,f$, and the composite path $fe$, commutativity and observation preservation hold on all paths. Here $h$ is a non-injective protocol morphism forgetting the second coordinate.

For rings and modules as well, reading back the operations of Example 1.6 recovers ordinary rings and modules. All structure-preserving morphisms are then pairs of a ring homomorphism and a semilinear module map with respect to it; when the coefficient ring $R$ is fixed, they are precisely $R$-linear maps. When additional quantities or observations are attached, the corresponding commutativity equations become additional conditions on these $\mathrm{Hom}$-sets.

We now have the objects and morphisms to be restricted and assembled locally in the next chapter. In subsequent parts, when families of realizations are represented geometrically, the original semantics will always be recovered via comparison with the independent objects and all morphisms constructed here.

[Previous: Chapter 1](../ch01-atoms-laws-theories/) · [Part I](../) · [Next: Chapter 3 — Contexts and Local Models](../ch03-contexts-and-local-models/)
