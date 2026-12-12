---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Chapter 1: Atoms, Laws, and Theories — AAT Monograph"
heading: "Chapter 1: Atoms, Laws, and Theories"
eyebrow: "Part I · Chapter 1"
abstract: "Formulates the typed Atom vocabulary, signatures (sorts, total and partial operations, relations, quantities), positive formulas, Laws and residuals, raw presentations, substitutions, theory interpretations, and observations and readings."
description: "Chapter 1 of the SHIGURE monograph on Algebraic Architecture Theory: Atom vocabularies, signatures, positive formulas, Laws, substitutions, theory interpretations, and readings."
order: 103
llmsLabel: "AAT Ch. 1: Atoms, Laws, and Theories (EN)"
sourcePath: "docs/aat/algebraic_geometric_theory/part_1/chapter_1_atoms_laws_theories.md"
---

What is to be distinguished in a system, which operations and quantities are to be read, and what conditions must they satisfy? In this chapter we formalize that specification by means of signatures and Laws. We first separate syntactic declarations, the semantic structure carried by each object, and the value facts obtained by evaluating that structure; on that basis we define typed terms, positive formulas, Laws, substitutions, theory interpretations, and observations and readings. This establishes the foundation for the categories of models and morphisms developed from Chapter 2 onward.

## 1.1 Common Atom Vocabulary and Individual Atoms

Declaring the name of an operation, assigning a concrete map to that name, and evaluating that map at a specific input to obtain a value are all distinct kinds of data. For example, a read name $get$ first has input and output types, then determines an actual map $get_A$ in each model $A$, and finally produces an evaluated value $get_A(a)$ at each state $a$. To make this distinction explicit, we define an Atom vocabulary as follows.

**Definition 1.1 (Typed Atom Vocabulary).**
An *Atom vocabulary* is data specifying the kinds of facts handled, together with the names, reference targets, and value types for each kind. In this chapter we use a vocabulary distinguishing the following 7 kinds:

| Kind | Data held in declarations | Fact after interpreting a structure |
| --- | --- | --- |
| sort | Type name $s$ | $a\in X_s(A)$ |
| operation | Name $f$, input sort tuple, output sort | $f_A(\boldsymbol a)=b$ |
| relation | Name $r$, argument sort tuple | $\boldsymbol a\in r_A$ |
| partial operation | Name $p$, input sort tuple, output sort, names for domain and graph | $\boldsymbol a\in D_p^A$, $p_A(\boldsymbol a)=b$ |
| quantity | Name $q$, input sort tuple, value sort | $q_A(\boldsymbol a)=c$ |
| Law | Name, role, input formula, satisfaction formula | Evaluation of formulas at specified inputs |
| formula occurrence | Name of declaration carrying the formula, position in finite syntax tree | Evaluation of that subformula |

Each kind is distinguished by a tag, and names are compared with their types.

To separate syntactic facts from semantic facts, we introduce two sets:
- The set of declarations and formula occurrences contained in a raw presentation $\mathcal P$ (defined in [Definition 1.7](#14-presentations-substitutions-and-morphisms-of-theories)) is written $\mathrm{At}_{\mathrm{dec}}(\mathcal P)$.
- Given a structure $A$, the disjoint union of the resulting facts for states, operation graphs, relations, domains, and quantities is written $\mathrm{At}_{\mathrm{val}}(A)$.

For example, the operation-fact component is

```math
\{(f,\boldsymbol a,b)\mid b=f_A(\boldsymbol a)\}.
```

Because the input $\boldsymbol a$ is retained as part of the tag, even if two distinct inputs yield the same output, they remain distinct facts. Moreover, for a partial operation $p$, only inputs satisfying $\boldsymbol a\in D_p^A$ appear in the operation graph.

Obtaining a structure from declarations requires specifying interpretations for carriers, maps, and relations. Obtaining value facts from a structure further requires evaluating each operation and quantity. By contrast, an observation—as a map choosing what to read from structures or facts—is defined in [Section 1.5](#15-observations-and-readings).

## 1.2 Declarations of Sorts, Operations, Relations, Partial Operations, and Quantities

Next we define a *signature*, which bundles declarations of sorts, operations, relations, partial operations, and quantities, together with its semantic interpretation data. We also introduce the graph representation and structural axioms needed to treat maps, including partial operations, within positive logic.

**Definition 1.2 (Signature and Interpretation Data).**
A *signature* $\Sigma$ consists of a small set of sorts $S$ together with four small families of names:

1. Total operations $f:(s_1,\ldots,s_n)\to t$.
2. Relations $r\subseteq(s_1,\ldots,s_n)$.
3. Partial operations $p:(s_1,\ldots,s_n)\rightharpoonup t$.
4. Quantities $q:(s_1,\ldots,s_n)\to v$, where $v$ is a value sort; a quantity is treated as a marked total operation.

The arity $n$ of every declaration is finite, and $n=0$ (constants and propositions) is allowed. Partial quantities are declared as partial operations. Whenever a value sort is required to carry a ring structure, its ring operations and ring Laws are likewise declared explicitly.

Interpretation data defining a *structure* $A$ of signature $\Sigma$ consists of the following tuple:

- For each sort $s\in S$, a small set (the *carrier*) $X_s(A)$.
- For each total operation $f$ and each quantity $q$, total maps $f_A,q_A$.
- For each relation $r$, a subset $r_A\subseteq\prod_iX_{s_i}(A)$.
- For each partial operation $p$, a domain and partial map

  ```math
  D_p^A\subseteq\prod_iX_{s_i}(A),\qquad
  p_A:D_p^A\longrightarrow X_t(A).
  ```

Here the empty product is a singleton set. Consequently, declaring a total constant (a total operation with $n=0$) requires the carrier of its value sort to contain at least one element.

To each partial operation $p$, we associate two atomic relation symbols $D_p(\boldsymbol x)$ and $G_p(\boldsymbol x,y)$. Their interpretations in a structure $A$ are the domain $D_p^A$ and the graph $G_p^A=\{(\boldsymbol a,p_A(\boldsymbol a))\mid\boldsymbol a\in D_p^A\}$, respectively. Similarly, to each total operation $f$ and quantity $q$ we attach graph symbols $G_f,G_q$. These graph relations are not chosen independently of the maps; they are uniquely determined by the chosen maps.

Using the graph description, the following five sequents hold in every structure. Here subscripts such as $\vdash_{\boldsymbol x,y,z}$ denote the typed context of all displayed free variables.

**Equation (1.1)**

```math
\begin{aligned}
G_f(\boldsymbol x,y)\wedge G_f(\boldsymbol x,z)
  &\ \vdash_{\boldsymbol x,y,z}\ y=z,
&
\top&\ \vdash_{\boldsymbol x}\ \exists y\,G_f(\boldsymbol x,y),\\
G_p(\boldsymbol x,y)\wedge G_p(\boldsymbol x,z)
  &\ \vdash_{\boldsymbol x,y,z}\ y=z,
&
G_p(\boldsymbol x,y)&\ \vdash_{\boldsymbol x,y}\ D_p(\boldsymbol x),\\
D_p(\boldsymbol x)&\ \vdash_{\boldsymbol x}\ \exists y\,G_p(\boldsymbol x,y).
\end{aligned}
```

For quantities, we use the same two sequents as for total operations. Conversely, given graph relations satisfying these conditions, extracting the unique output values recovers the total and partial maps. We call Equation (1.1) the **structural axioms for graphs**. They are foundational axioms for writing maps as graphs prior to imposing the Laws of any individual theory.

When one wishes to express the domain of a partial operation $p$ via an inclusion from another sort $d$, one declares the component maps $j_i:d\to s_i$ as total operations. Compatibility between this presentation and the domain $D_p$ of the partial operation can be specified by the following Laws:

**Equation (1.2)**

```math
\begin{aligned}
\bigwedge_i j_i(z)=j_i(z')&\ \vdash_{z,z':d}\ z=z',\\
D_p(\boldsymbol x)&\ \dashv\vdash_{\boldsymbol x}\
  \exists z:d\,\bigwedge_i j_i(z)=x_i.
\end{aligned}
```

Here $\dashv\vdash$ denotes bidirectional entailment. The first sequent states that the family of maps $(j_i)_i$ is injective, and the second states that its image coincides with the domain $D_p$. Concrete subsets are chosen on the structure side, while compatibility conditions demanded between declarations are imposed as Laws.

## 1.3 Law Inputs, Formulas, Evaluation, and Satisfaction

In this section we define typed terms built from a signature together with their partial evaluation, positive formulas, and Laws as sequents of positive formulas. Furthermore, for equational Laws whose value sort is a commutative ring, we define residuals, preparing the bridge to the geometric constructions of Chapter 5.

**Definition 1.3 (Terms and Partial Evaluation).**
Terms and positive formulas are treated up to $\alpha$-equivalence by sort-preserving renaming of bound variables. In substitution, translation, and value-graph constructions, bound variables of $\mathrm{let}$ and $\exists$ are renamed as needed to avoid capturing free variables.

A finite variable context is written $\Gamma=(x_1:s_1,\ldots,x_n:s_n)$, and its product of carriers in a structure $A$ is $X_\Gamma(A)=\prod_iX_{s_i}(A)$. Typed *terms* are generated from variables, finite applications of total operations, partial operations, and quantities, and finite binding expressions $\mathrm{let}\,z=t\mathrm{\,in\,}s$. A term is purely a syntax tree; its value is determined only after supplying a structure and an input.

For a structure $A$ and an input $\gamma\in X_\Gamma(A)$, the evaluation $\mathrm{ev}_A(t,\gamma)$ is defined partially as follows. We write $\mathrm{Dom}_A(t)$ for the set of inputs at which the term $t$ is defined.

- **Variables**: return the corresponding coordinate component.
- **Application of an operation or quantity**: first evaluate all argument terms. If any argument is undefined, the entire application term is undefined. When all arguments are defined, apply the map directly for a total operation or quantity; for a partial operation $p$, apply $p_A$ if and only if the tuple of values lies in the domain $D_p^A$.
- **Binding expression $\mathrm{let}\,z=t\mathrm{\,in\,}s$**: first evaluate $t$, bind the resulting value to $z$, and then evaluate the body $s$. Even if $z$ does not occur in $s$, $t$ is evaluated first (so if $t$ is undefined, the entire binding expression is undefined).

To express this partial evaluation as a finite logical formula, we define inductively along the syntax tree a positive formula $E_t(\boldsymbol x,y)$ representing the value graph of $t$. For a variable, $E_{x_i}(\boldsymbol x,y)$ is $x_i=y$; for an operation application $t=e(t_1,\ldots,t_m)$ (including partial operations), we set

**Equation (1.3)**

```math
E_t(\boldsymbol x,y):=
\exists z_1\cdots z_m
\left(\bigwedge_{j=1}^m E_{t_j}(\boldsymbol x,z_j)
 \wedge G_e(z_1,\ldots,z_m,y)\right).
```

For a binding expression, the value graph is

```math
E_{\mathrm{let}\,z=t\mathrm{\,in\,}s}(\boldsymbol x,y) :=\exists z\,(E_t(\boldsymbol x,z)\wedge E_s(\boldsymbol x,z,y)),
```

where the bound variable $z$ is chosen fresh so as not to collide with other free variables. We further set $\mathrm{Def}_t(\boldsymbol x):=\exists y\,E_t(\boldsymbol x,y)$ for the definedness formula. By induction on the syntax tree and single-valuedness of graphs, $A\models E_t(\gamma,b)$ holds if and only if $t$ is defined at $\gamma$ and its value is $b$. Hence $E_t$ is always single-valued, and the satisfaction locus of $\mathrm{Def}_t(\boldsymbol x)$ is precisely $\mathrm{Dom}_A(t)$.

**Definition 1.4 (Positive Formulas).**
*Basic atomic formulas* are equalities between variables of the same sort, declared relations applied to variables, and operation graph or domain relations applied to variables. Formulas built from basic atomic formulas using the truth constants $\top,\bot$, finite conjunction, finite disjunction, and existential quantification are called **positive formulas**. The empty conjunction is $\top$ and the empty disjunction is $\bot$. Satisfaction in a structure $A$ is defined as usual by equality, subset membership, logical connectives, and existence of a witness in the carrier of the quantified sort.

Atomic formulas taking terms as arguments are defined as abbreviations using the value graphs of Equation (1.3). For example, relational atomic formulas and term equalities expand as

**Equation (1.4)**

```math
\begin{aligned}
r(t_1,\ldots,t_m)
&:=\exists z_1\cdots z_m
  \left(\bigwedge_j E_{t_j}(\boldsymbol x,z_j)\wedge r(\boldsymbol z)\right),\\
t=t'&:=\exists y\,(E_t(\boldsymbol x,y)\wedge E_{t'}(\boldsymbol x,y)).
\end{aligned}
```

Domain formulas $D_p(t_1,\ldots,t_m)$ and graph formulas $G_e(t_1,\ldots,t_m,t')$ are read in the same way as relations, by conjoining the value graphs of all arguments and existentially quantifying fresh variables for their values. Under this convention, for a partial term $t$, the equality $t=t$ holds precisely when $t$ is defined, i.e., $\mathrm{Def}_t$. Therefore, reflexivity of equational logic applies unconditionally only to variable equalities; substituting a partial term requires carrying its definedness condition.

**Definition 1.5 (Laws and Roles).**
A *Law* $\ell$ consists of a finite variable context $\Gamma_\ell$, a positive formula $\iota_\ell$ specifying the input domain, and a positive formula $\chi_\ell$ expressing the satisfaction condition. The input set $I_\ell^A$ in a structure $A$ and satisfaction $A\models\ell$ of the Law are defined by

**Equation (1.5)**

```math
\begin{aligned}
I_\ell^A&=\{\gamma\in X_{\Gamma_\ell}(A)\mid A\models\iota_\ell(\gamma)\},\\
A\models\ell
&\quad\Longleftrightarrow\quad
  \forall\gamma\in I_\ell^A,\ A\models\chi_\ell(\gamma).
\end{aligned}
```

A Law is also written as a sequent $\iota_\ell\vdash_{\Gamma_\ell}\chi_\ell$. Because the sorts, Law name, and input formula are retained as data, different input ranges may be specified even for the same conclusion formula. For an equational Law imposed globally, we take $\iota_\ell=\top$. For equations involving partial operations, one specifies explicitly whether the required definedness is demanded in the input condition or in the conclusion.

A **theory** $\mathbb T$ consists of a signature together with a small family of mandatory Laws. Within the same language, we distinguish three roles for Laws:

- **Mandatory Laws**: Laws imposed as defining conditions of models.
- **Additional Laws**: conditions used to study the family of models satisfying them in addition to the mandatory Laws.
- **Derived Laws**: Laws accompanied by a derivation from the mandatory Laws and the structural axioms for graphs.

The inference rules used for derivations and their soundness are given in [Appendix A](../appendix-a-positive-logic/). We strictly distinguish assigning a role to a Law from actually possessing a proof that the Law holds.

For a ring-valued equational Law, the ordered pair of terms $(t,t')$ prior to the expansion of Equation (1.4) is also retained as syntactic data; this fixes the sign of the residual.

For an equational Law $\ell=(\iota_\ell\vdash_{\Gamma_\ell}t=t')$ whose value sort is a commutative ring $R_A$, we define the set of inputs where both sides evaluate by $J_\ell^A:=I_\ell^A\cap\mathrm{Dom}_A(t)\cap\mathrm{Dom}_A(t')$, and define the **residual** $\rho_{\ell,A}:J_\ell^A\to R_A$ on it by

**Equation (1.6)**

```math
\rho_{\ell,A}(\gamma)
  =\mathrm{ev}_A(t,\gamma)-\mathrm{ev}_A(t',\gamma).
```

On the set $J_\ell^A$, satisfaction of the equation $t=t'$ is equivalent to vanishing of the residual. Hence satisfaction of the entire Law $A\models\ell$ is equivalent to $J_\ell^A=I_\ell^A$ together with $\rho_{\ell,A}(\gamma)=0$ for all $\gamma\in J_\ell^A$. Constructing polynomials from ring operations and finite terms and cutting out geometric spaces via residuals connects directly to [Chapter 5](../ch05-quantities-and-law-geometry/).

The following examples show that everything from software design structures to classical algebraic structures can be written in this single language of signatures and Laws.

**Example 1.6 (Laws Written in the Same Language).**

**Lenses.** Declare two sorts $S,V$ and total operations $g:S\to V$ and $p:S\times V\to S$, and impose for all inputs

**Equation (1.7)**

```math
p(a,g(a))=a,\qquad
g(p(a,v))=v,\qquad
p(p(a,v),w)=p(a,w).
```

The variable contexts of the three equations are $(a:S)$, $(a:S,v:V)$, and $(a:S,v:V,w:V)$, respectively. For instance, for any set $C$, setting $S=V\times C$, $g(v,c)=v$, and $p((v,c),w)=(w,c)$ satisfies all three equations: evaluating both sides yields $(v,c)$, $w$, and $(w,c)$, respectively.

**Paths.** Take the vertices of a directed graph as sorts and its edges as unary total operations. For operation terms $t_\alpha,t_\beta$ corresponding to two paths sharing the same source and target, impose $\top\vdash_{x:s}t_\alpha(x)=t_\beta(x)$. For example, the equation $g(f(x))=x$ for $f:s\to t$ and $g:t\to s$ expresses that a round-trip operation restores the state.

**Rings and modules.** Declare operations $0,1,+,-,\cdot$ on a sort $R$ and impose the equational Laws of a commutative ring. Adding a sort $M$ with addition, zero, negation, and scalar action $R\times M\to M$, together with the abelian group laws and associativity, unitality, and bilinearity of the action, yields the theory of rings and modules over them. Here too every Law consists of a finite variable context and finite formulas. When one wishes to fix the coefficient ring, one fixes the carrier and ring structure of $R$ and restricts the $R$-component of morphisms to the identity map. Model categories with fixed data of this kind are formalized in [Definition 2.2](../ch02-models-and-morphisms/).

## 1.4 Presentations, Substitutions, and Morphisms of Theories

Distinguishing a *raw presentation* that retains concrete syntax from the *theory* it specifies, we now formalize term substitution, preservation laws along structure-preserving maps, and interpretations (morphisms) between theories.

**Definition 1.7 (Raw Presentation and Substitution).**
A **raw presentation** $\mathcal P$ is data listing the named declarations of a signature, the names and roles of Laws, the finite formulas of each Law, and the derivations attached to derived Laws. We write $\mathbb T_{\mathcal P}$ for the theory specified by the mandatory Laws of $\mathcal P$. While a raw presentation retains concrete syntactic forms and names, equivalence as theories is judged by derivability from Laws.

A **substitution** $\theta$ into a variable context $\Gamma=(x_i:s_i)_{i=1}^n$ is a family of terms $(\theta_i)_{i=1}^n$ of matching sorts over another variable context $\Delta$.
- Syntactic substitution $t[\theta]$ into a term is defined by renaming bound variables of $\mathrm{let}$ so as not to collide with free variables of the substituting terms, and replacing each free occurrence of $x_i$ in $t$ by $\theta_i$.
- Substitution $\varphi[\theta]$ into a positive formula is defined by substituting into the arguments of atomic formulas, expanding by the rules of Equation (1.4), and proceeding inductively along logical connectives, renaming bound variables of $\exists$ and $\mathrm{let}$ beforehand so as not to capture free variables of the substituting terms.

Setting $\mathrm{Def}_\theta:=\bigwedge_i\mathrm{Def}_{\theta_i}$ for the definedness formula of the entire substitution, the set of inputs in a structure $A$ satisfying $\mathrm{Def}_\theta$ is $D_{\theta,A}:=\bigcap_i\mathrm{Dom}_A(\theta_i)$, on which the evaluation map

**Equation (1.8)**

```math
\theta_A:D_{\theta,A}\longrightarrow X_\Gamma(A),\qquad
\delta\longmapsto
  \bigl(\mathrm{ev}_A(\theta_i,\delta)\bigr)_i
```

is defined. Substitution into a Law $\ell=(\iota_\ell\vdash_\Gamma\chi_\ell)$ is defined by

```math
\ell[\theta]:=
\bigl(\mathrm{Def}_\theta\wedge\iota_\ell[\theta]
  \ \vdash_\Delta\ \chi_\ell[\theta]\bigr).
```

Even substituting terms for variables that do not actually occur in the formulas are included in the conjunction $\mathrm{Def}_\theta$. When substitution is applied under an input condition $\eta$ for which $\eta\vdash_\Delta\mathrm{Def}_\theta$ is provable, the definedness conjunction $\mathrm{Def}_\theta$ may be omitted in the Law with $\eta$ added to the premise.

Under substitution into a ring-valued equational Law, the retained ordered pair is sent to $(t[\theta],t'[\theta])$, so $\rho_{\ell[\theta],A}$ is defined as the difference in this order.

We next collect the compatibility of substitution with evaluation and the preservation properties along structure-preserving maps.

**Theorem 1.8 (Substitution, Evaluation, and Preservation by Structure Morphisms).**
For any signature, structures $A,B$, finite typed term $t:s$, and positive formula $\varphi$, the following hold:

**(1)** For every input $\delta\in D_{\theta,A}$, $t[\theta]$ is defined at $\delta$ if and only if $t$ is defined at $\theta_A(\delta)$, and when defined,
$\mathrm{ev}_A(t[\theta],\delta)=\mathrm{ev}_A(t,\theta_A(\delta))$.
Under the same hypothesis, for every positive formula $\varphi$,
$A\models\varphi[\theta](\delta)\Longleftrightarrow A\models\varphi(\theta_A(\delta))$.

**(2)** Suppose a family of maps $h_s:X_s(A)\to X_s(B)$ indexed by sorts commutes with all total operations and quantities, preserves all relations, and satisfies for each partial operation $p$:

**Equation (1.9)**

```math
\begin{aligned}
h_{\boldsymbol s}(D_p^A)&\subseteq D_p^B,\\
h_r(p_A(\boldsymbol a))&=p_B(h_{\boldsymbol s}(\boldsymbol a))
\quad(\boldsymbol a\in D_p^A),
\end{aligned}
```

where $r$ is the output sort of $p$ and $h_{\boldsymbol s}$ is the product of component maps for its input sort tuple. Then $\gamma\in\mathrm{Dom}_A(t)$ implies $h_\Gamma\gamma\in\mathrm{Dom}_B(t)$ and

**Equation (1.10)**

```math
h_s(\mathrm{ev}_A(t,\gamma))
  =\mathrm{ev}_B(t,h_\Gamma\gamma).
```

Moreover, $A\models\varphi(\gamma)$ implies $B\models\varphi(h_\Gamma\gamma)$. In particular, for every Law $\ell$, the inclusion of input sets $h_{\Gamma_\ell}(I_\ell^A)\subseteq I_\ell^B$ holds.

**(3)** Under the hypotheses of (2), suppose that the map $h_R:R_A\to R_B$ on the value sort is a ring homomorphism. For an equational Law $\ell$ and an input $\gamma\in J_\ell^A$, we have $h_{\Gamma_\ell}\gamma\in J_\ell^B$ and

**Equation (1.11)**

```math
h_R(\rho_{\ell,A}(\gamma))=\rho_{\ell,B}(h_{\Gamma_\ell}\gamma).
```

Furthermore, for a substitution $\theta$,

```math
J_{\ell[\theta]}^A
 =\{\delta\in D_{\theta,A}\mid\theta_A(\delta)\in J_\ell^A\},
```

and on this set $\rho_{\ell[\theta],A}(\delta)=\rho_{\ell,A}(\theta_A\delta)$.

**Proof.**
**(1)** We first prove the claim for terms $t$ by induction on the syntax tree of $t$.
For a variable, this is immediate from the definition in Equation (1.8).
For an operation application $e(t_1,\ldots,t_m)$, by the induction hypothesis the definedness and value of each argument term agree on both sides. For a total operation or quantity, the same map acts on the same tuple of values. For a partial operation $p$, the tuple of values tested for membership in $D_p^A$ is identical, so definedness agrees, and when defined the same map $p_A$ is applied.
For a binding expression $\mathrm{let}\,z=t_1\mathrm{\,in\,}t_2$, applying the induction hypothesis to $t_1$ gives agreement of definedness and value; assigning that common value to $z$ and applying the induction hypothesis to $t_2$ completes the step. This proves the claim for terms.

Next we perform structural induction on positive formulas $\varphi$. Atomic formulas are expanded via Equation (1.4) into value graphs and basic atomic formulas, using the agreement of argument term evaluations just proved. For conjunction and disjunction, apply the induction hypothesis to each component. For existential quantification, assign the same witness to the bound variable renamed to avoid capture; since the values of the substituting terms do not depend on that bound variable, the equivalence holds in both directions.

**(2)** The claim for terms $t$ is also proved by induction on the syntax tree.
For variables, it is immediate from the definition of the component maps.
For total operations and quantities, apply the induction hypothesis to each argument and use commutativity with the operation.
For a partial operation $p$, the image of the argument tuple obtained by the induction hypothesis lies in $D_p^B$ by the first condition of Equation (1.9), and the output values agree by the second condition.
For a binding expression, map the evaluated value of the first term via the corresponding sort map and apply the induction hypothesis to the body under the extended assignment.

For positive formulas $\varphi$, we perform a separate structural induction. Atomic equalities are preserved because maps preserve equality; atomic relations by hypothesis; and graph and domain relations by commutativity of operations and Equation (1.9). Conjunction carries each satisfied component, disjunction carries whichever branch holds, $\top$ always holds, and implication from $\bot$ holds vacuously. If an existential formula $\exists y:t\,\psi(\gamma,y)$ has a witness $b$, then by the induction hypothesis $B\models\psi(h_\Gamma\gamma,h_t(b))$. The claim for input sets follows by applying this result to $\varphi=\iota_\ell$.

**(3)** Combining preservation of input sets from (2) with preservation of definedness of both sides of the equation yields $h_{\Gamma_\ell}(J_\ell^A)\subseteq J_\ell^B$. At any point of this set, applying Equation (1.10) to both sides and using the ring homomorphism property $h_R(x-y)=h_R(x)-h_R(y)$ gives Equation (1.11).
For substitution, since the input condition of $\ell[\theta]$ includes $\mathrm{Def}_\theta$, we have $J_{\ell[\theta]}^A\subseteq D_{\theta,A}$. Applying (1) to the input formula $\iota_\ell$ and to both sides of the equation gives the equality characterizing $J_{\ell[\theta]}^A$, and taking the difference of evaluated values on this set yields $\rho_{\ell[\theta],A}(\delta)=\rho_{\ell,A}(\theta_A\delta)$. $\square$

Next we define a *theory interpretation* as a syntactic translation connecting different theories.

**Definition 1.9 (Theory Interpretation).**
An *interpretation* $u:\mathbb T\to\mathbb T'$ between theories consists of the following translation data and derivations:

- A map on sorts $s\mapsto u(s)$.
- For each total operation or quantity $f$, a term $\tau_f$ of the translated input and output sorts, together with a derivation in $\mathbb T'$ of totality $\top\vdash\mathrm{Def}_{\tau_f}$.
- For each relation $r$, a positive formula $\varphi_r$ over the translated argument sorts.
- For each partial operation $p$, a term $\tau_p$ and a positive domain formula $\delta_p$ of the translated sorts, together with a derivation in $\mathbb T'$ of $\delta_p\dashv\vdash\mathrm{Def}_{\tau_p}$.
- For each mandatory Law $\iota_\ell\vdash\chi_\ell$ of $\mathbb T$, a derivation of the translated sequent $u\iota_\ell\vdash u\chi_\ell$ from the mandatory Laws of $\mathbb T'$ and the structural axioms for graphs.

From this data, translations of formulas and terms are defined as follows:
- **Base case**: send each variable term $x_i:s_i$ to $x_i:u(s_i)$, and set $u(\top)=\top$, $u(\bot)=\bot$.
- **Translation of formulas**: send graph symbols $G_f,G_p$ to the value graphs $E_{\tau_f},E_{\tau_p}$, domain symbols $D_p$ to $\delta_p$, and relation symbols $r$ to $\varphi_r$. Send equalities and variables to equalities and variables of the corresponding sorts, and extend inductively over conjunction, disjunction, and existential quantification. Formulas containing non-variable terms are first expanded via Equations (1.3)–(1.4) and then translated.
- **Translation of terms**: send an operation application $e(t_1,\ldots,t_m)$ to the finite binding expression that binds the values of the translated $t_1,\ldots,t_m$ in order to fresh variables $z_1,\ldots,z_m$ and evaluates $\tau_e(\boldsymbol z)$. Using binding expressions ensures that even if $\tau_e$ does not use some of its variables, the definedness of all original arguments is preserved. An existing binding expression is translated by translating its two subterms.

**Equality** of two interpretations is defined by requiring that their sort maps agree and that for every operation, relation, and domain, their translated value graphs, relation formulas, and domain formulas are mutually derivable in $\mathbb T'$. The specific choice of derivation trees is not part of morphism equality. Moreover, because value graphs are compared, agreement of operation definedness is automatically included in equality.

The identity translation preserves sorts and primitive symbols, sending an operation $e$ to $e(\boldsymbol x)$, a relation $r$ to $r(\boldsymbol x)$, and a domain to $D_p(\boldsymbol x)$. The candidate composite of two interpretations $u:\mathbb T\to\mathbb T'$ and $v:\mathbb T'\to\mathbb T''$ is constructed by composing the sort maps and applying the translation of $v$ to the operation terms, relation formulas, and domain formulas of $u$. In [Lemma A.3 and Proposition A.4 of Appendix A](../appendix-a-positive-logic/), using mutual derivability of value graphs and formulas, we prove that composition satisfies the conditions of an interpretation, is independent of representatives, and satisfies the unit and associativity laws. The category whose objects are theories and whose morphisms are interpretations modulo this equivalence relation is called the **category of theories** $\mathbf{Th}$.

The next example shows why carrying the domains of partial operations and the input conditions of Laws explicitly in Definition 1.9 is indispensable.

**Example 1.10 (Necessity of Carrying Domains and Input Conditions).**
Consider a single sort $S=\{0,1\}$, a constant $c=1$, and a partial unary operation $p$. In structure $A$, set $D_p^A=\{0,1\}$ and $p_A(a)=a$; in structure $B$, set $D_p^B=\{0\}$ and $p_B(0)=0$. Even matching identical names, the identity state map fails to send $1$ into the domain of $p_B$. Consequently, the equation $p(c)=c$ holds in $A$ but fails in $B$ because its left-hand side is undefined.

Moreover, $B$ satisfies the Law $D_p(x)\vdash_x p(x)=x$ but does not satisfy $\top\vdash_x p(x)=x$. Consider the candidate translation from the theory with the latter as a mandatory Law to the theory with the former as a mandatory Law, sending the sort and all primitive symbols to the same names. Because the target model $B$ fails to satisfy the translated Law, by soundness no derivation exists, and this candidate is not an interpretation in the sense of Definition 1.9. This illustrates why Law input conditions and the definedness demanded on those inputs are an essential part of translation.

The positive formulas adopted in this chapter are preserved unidirectionally along general structure-preserving morphisms, including non-injective and non-surjective ones. By contrast, if one adopts a language containing negation, one must reselect the class of admissible morphisms and establish the corresponding preservation proof. For instance, a map collapsing two points to one does not preserve $x\ne y$. On the other hand, if one restricts to morphisms that are bijective on every sort and both preserve and reflect every atomic relation, then truth values of formulas agree inductively for negation, conjunction, disjunction, existential quantification, and universal quantification alike: negation follows from equivalence of truth values, and quantification from bijective correspondence of witnesses or arbitrary elements. In this way, whenever another syntax is adopted, preservation laws are proved and verified for each connective introduced.

## 1.5 Observations and Readings

Finally, we define an *observation* reading values out of a model, and a *reading* bundling the full choice of theory, observation, context, and coefficients.

**Definition 1.11 (Specification of Observations and Readings).**
An **observation** on a specified sort $s$ of a structure $A$ is a pair consisting of a value set $O$ and a map $o_A:X_s(A)\to O$. When observing multiple sorts or tuples of inputs simultaneously, one uses a map whose domain is the Cartesian product of their carriers. Separately, an observation on a family of structures $\mathcal U$ is given as a map $q:\mathcal U\to B$. Because reading states of a single structure and distinguishing members of a family of realizations have different domains, the two are treated distinctly.

A **reading** is the totality of choices specifying which signature and Laws, which observations, which declaration context and cover, and which value structures are used to read an object. Declaration contexts and covers are defined in [Chapter 3](../ch03-contexts-and-local-models/). For readings using coefficient rings, the coefficients and coefficient realization scheme are retained as well.

To compare two readings, we use a theory interpretation $u$ together with the pullback model $u^*B$ constructed in [Theorem 2.4](../ch02-models-and-morphisms/). Concretely, one specifies a state morphism $h:A\to u^*B$ and a map of observation values $\alpha:O\to O'$, imposing the required observation commutativity

**Equation (1.12)**

```math
o_B\circ h_s=\alpha\circ o_A.
```

When contexts or coefficients are also changed simultaneously, the corresponding maps and their commutativity with restriction and evaluation are supplied as well. Whether two states having the same observation value may be identified as a single state is a separate question, requiring a further check of whether that identification transports operations.

A structure-preserving morphism $h$ transports state Atoms and graph Atoms via its component maps, and relation Atoms and domain Atoms via Theorem 1.8. In this way, concrete Atom facts are linked to evaluation in the declared language. In the next chapter, we use these same preservation conditions to construct categories of models and pullback functors along theory interpretations.

[Part I](../) · [Common Notation](../notation/) · [Next: Chapter 2 — Semantic Objects and Morphisms](../ch02-models-and-morphisms/)
