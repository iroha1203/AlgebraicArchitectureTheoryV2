---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Appendix A: Derivations and Soundness of Positive Logic — AAT Monograph"
heading: "Appendix A: Derivations and Soundness of Positive Logic"
eyebrow: "Appendix A"
abstract: "Specifies the sequent calculus for positive logic used for Law derivations and composition of theory interpretations in Chapter 1, proves soundness with respect to model satisfaction, and proves translation of derivations and category axioms for Th."
description: "Appendix A of the AAT Monograph: positive logic derivation rules, soundness in models, translation of derivations along theory interpretations, and construction of the category of theories Th."
order: 116
llmsLabel: "AAT Appendix A: Positive Logic"
sourcePath: "docs/aat/algebraic_geometric_theory/appendix_a_positive_logic.md"
---

In this appendix we specify the proof system of positive logic used for Law derivations and composition of theory interpretations introduced in [Chapter 1](../ch01-atoms-laws-theories/), and prove its soundness together with basic properties of translation. The syntax consists of equalities of variables, atomic formulas applying relations, domains, and graphs to variables, and the logical connectives $\top,\bot,\wedge,\vee,\exists$. Every formula and every derivation tree is finite, while the family of all Laws belonging to a theory may be an arbitrary small set.

## A.1 Derivation Rules

Formulas are treated modulo $\alpha$-equivalence of bound variables. All substitutions below are capture-avoiding; in particular, in $\varphi[y/x]$ of Rule 6, bound variables in $\varphi$ are renamed so as not to collide with $y$.

A sequent $\varphi\vdash_\Gamma\psi$ expresses that for every assignment in the typed variable context $\Gamma$, satisfaction of $\varphi$ implies satisfaction of $\psi$. When there exists a derivation built in finitely many steps from the following seven groups of rules, we write $\mathbb T\vdash(\varphi\vdash_\Gamma\psi)$.

1. **Assumptions and cut.** Reflexivity $\varphi\vdash\varphi$ is admitted. From $\varphi\vdash\psi$ and $\psi\vdash\theta$, one derives $\varphi\vdash\theta$ (cut). Moreover, all required Laws of the theory $\mathbb T$ and the structural axioms of operation graphs for the signature (Equation (1.1)) are admitted as premises.
2. **Variables.** Variable substitution along any sort-preserving map from all variables of a context $\Gamma$ to variables of another context $\Delta$ is admitted; this map is specified also on variables of $\Gamma$ that do not occur free in the formulas. Adding unused variables to a context is also admitted. In both cases, bound variables are renamed in advance to avoid capture of free variables.
3. **Truth and falsity.** $\varphi\vdash\top$ and $\bot\vdash\varphi$ are admitted.
4. **Conjunction.** Projections $\varphi\wedge\psi\vdash\varphi$ and $\varphi\wedge\psi\vdash\psi$ are admitted. From $\theta\vdash\varphi$ and $\theta\vdash\psi$, one derives $\theta\vdash\varphi\wedge\psi$.
5. **Disjunction.** Injections $\varphi\vdash\varphi\vee\psi$ and $\psi\vdash\varphi\vee\psi$ are admitted. From $\theta\wedge\varphi\vdash\chi$ and $\theta\wedge\psi\vdash\chi$, one derives $\theta\wedge(\varphi\vee\psi)\vdash\chi$.
6. **Existential quantification.** Whenever $y$ is a variable of the appropriate sort in $\Gamma$, existential introduction $\varphi[y/x]\vdash_\Gamma\exists x\,\varphi$ is admitted. Whenever $x$ does not occur free in $\theta,\chi,\Gamma$, from $\theta\wedge\varphi\vdash_{\Gamma,x}\chi$ one derives existential elimination $\theta\wedge\exists x\,\varphi\vdash_\Gamma\chi$.
7. **Equality.** Reflexivity $\top\vdash_x x=x$ is admitted. For variables $x,y$ of the same sort, $x=y\wedge\varphi(x,\boldsymbol z)\vdash\varphi(y,\boldsymbol z)$ is admitted via capture-avoiding substitution.

Finite conjunctions and disjunctions are handled by combining the binary rules with the truth constants $\top,\bot$.
The functionality (single-valuedness) of the value graph of a general term, used below, is derived in Step 1 of the proof of Proposition A.2 in Section A.3 solely from the basic rules above and the structural axioms of graphs. Because that inductive derivation depends neither on the substitution rule for partial terms nor on translation of derivations, it may be used first.

For substitution of partial terms $\theta=(\theta_i)$, as in Definition 1.7 of Chapter 1, the definedness $\mathrm{Def}_\theta$ of all substituted terms $\theta_i$ is adjoined to the input condition of a Law. In derivations, one introduces fresh variables $x_i$ and the conjunction of value graphs $\bigwedge_i E_{\theta_i}(\boldsymbol d,x_i)$, applies variable substitution to the original sequent, and existentially quantifies their values. By single-valuedness of graphs and structural induction on formulas, $\exists\boldsymbol x\,(\bigwedge_i E_{\theta_i}\wedge\varphi(\boldsymbol x))$ is interderivable with $\mathrm{Def}_\theta\wedge\varphi[\theta]$. Indeed, for atomic formulas one substitutes equal values by single-valuedness; for conjunctions one equates the two tuples of witnesses by single-valuedness; for disjunctions one passes to the branch that holds; and for existential quantifications one transfers witnesses while avoiding variable capture. Hence a derivation of $\varphi\vdash_\Gamma\psi$ yields a derivation of $\mathrm{Def}_\theta\wedge\varphi[\theta]\vdash_\Delta\psi[\theta]$. When totality can be derived for every $\theta_i$, one derives $\mathrm{Def}_\theta$ and discharges this premise.

Furthermore, because empty carriers are permitted, removing unused variables from a context is not an unconditional rule.

## A.2 Soundness

We first verify that the derivation rules of Section A.1 are sound with respect to semantic satisfaction in models.

**Proposition A.1 (Soundness of derivations).**
If a structure $A$ satisfies all required Laws of a theory $\mathbb T$ and $\mathbb T\vdash(\varphi\vdash_\Gamma\psi)$, then for every assignment $\gamma\in X_\Gamma(A)$, $A\models\varphi(\gamma)$ implies $A\models\psi(\gamma)$.

**Proof.**
We proceed by induction on the height of the derivation tree.

- **Base cases**: The required Laws of the theory hold directly by the assumption that $A$ is a model, and the structural axioms of graphs (Equation (1.1)) hold by the definitions of total and partial maps.
- **Assumptions, cut, variables, truth/falsity, conjunction, disjunction**: Assumptions and cut correspond to reflexivity and transitivity of implication. For variable substitution, pull back the assignment along the variable map to the corresponding components; for adding unused variables to a context, restrict the given assignment. The rules for truth, falsity, and conjunction follow immediately from the definitions of satisfaction. For disjunction elimination, apply the induction hypothesis to whichever branch holds under the given assignment.
- **Existential quantification**: For existential introduction, take the $y$-component of the assignment directly as the witness. For existential elimination, assign a witness $a\in X_s(A)$ for the premise $\exists x\,\varphi$ to $x$ and apply the induction hypothesis to obtain satisfaction of $\chi$. Since $x$ does not occur free in $\theta,\chi$, the resulting satisfaction of $\chi$ is a statement over the original context $\Gamma$.
- **Equality**: Reflexivity of equality is immediate. For equality substitution, we use the fact that interchanging two variables assigned the same value does not change satisfaction of a formula, which follows by structural induction on logical connectives and existential quantification starting from the set-theoretic interpretation of atomic formulas.

This exhausts all last rules, completing the proof. □

## A.3 Translation and Derivations

In this section we prove three results in sequence concerning the theory interpretations of Definition 1.9. First we show that derivations are preserved under translation (Proposition A.2); next we verify that translation of terms and formulas is coherent with composition, identities, and equivalence of interpretations up to interderivability (Lemma A.3); finally we use these to prove that theories and interpretations form a category $\mathbf{Th}$ (Proposition A.4).

**Proposition A.2 (Translation of derivations).**
For a theory interpretation $u:\mathbb T\to\mathbb T'$ as in Definition 1.9, the translation of any sequent derivable in $\mathbb T$ is derivable in $\mathbb T'$.

**Proof.**
**1. Single-valuedness of the value graph of any term.**
We first show by induction on the syntax tree of a term $t$ that $E_t(\boldsymbol x,y)\wedge E_t(\boldsymbol x,z)\vdash y=z$ is derivable.
For a variable, this follows immediately from the equality rules. For an operation application, extract two tuples of existential witnesses from the expansion in Equation (1.3) and equate them using the induction hypothesis for each argument; after applying equality substitution, apply single-valuedness of the primitive graph (Equation (1.1)) and finish by existential elimination. This argument is identical for both total and partial operations. For a binding term $\mathrm{let}\,z=t_1\mathrm{\,in\,}t_2$, equate the values of the bound variable using single-valuedness of the first-evaluated term $t_1$, and then apply single-valuedness of the body $t_2$.

**2. Derivability of the translations of graph structural axioms.**
When the graph $G_f$ of a total operation (or quantity) is translated to $E_{\tau_f}$, its single-valuedness is the single-valuedness of a general term just proved, and its totality is precisely the derivation $\top\vdash\mathrm{Def}_{\tau_f}$ carried by the interpretation $u$. Single-valuedness for a partial operation $p$ is proved in the same way, and the implication from graph to domain together with existence of a value on the domain follow from the derivation $\delta_p\dashv\vdash\exists y\,E_{\tau_p}$ carried by the interpretation. Thus the translations of all structural axioms of graphs are derivable in $\mathbb T'$.

**3. Induction on the derivation tree.**
We translate any derivation in $\mathbb T$ to a derivation in $\mathbb T'$ by induction on its derivation tree. Applications of required Laws are replaced by the derivations of translated Laws attached to the interpretation $u$, and applications of graph structural axioms are replaced by the derivations from Step 2. For cut, truth/falsity, conjunction, disjunction, and existential rules, apply the corresponding inference rule to the translated formulas. Sorts of variables are mapped by $u$, and bound variables are renamed to remain fresh. Equality substitution still applies as the same equality substitution rule to the entire formula even when an atomic relation translates to a compound positive formula. This yields the translation of the derivation. □

**Lemma A.3 (Comparison of translations of terms and formulas).**
For theory interpretations $u:\mathbb T\to\mathbb T'$ and $v:\mathbb T'\to\mathbb T''$, the following interderivabilities hold in the respective target theories:

```math
\begin{aligned}
E_{u(t)}&\dashv\vdash u(E_t),&
\mathrm{Def}_{u(t)}&\dashv\vdash u(\mathrm{Def}_t),\\
(v\circ u)(\varphi)&\dashv\vdash v(u(\varphi)),&
\mathrm{id}(\varphi)&\dashv\vdash\varphi.
\end{aligned}
```

Here the translation data of $v\circ u$ are those of the candidate composite constructed in Definition 1.9. Moreover, if two interpretations $u,u':\mathbb T\to\mathbb T'$ satisfy the equality condition of Definition 1.9, then $u(\varphi)\dashv\vdash u'(\varphi)$ for every positive formula $\varphi$, and $E_{u(t)}\dashv\vdash E_{u'(t)}$ for every term $t$.

**Proof.**
**1. Translation comparison for value graphs and definedness.**
We prove the first claim $E_{u(t)}\dashv\vdash u(E_t)$ by induction on the syntax tree of $t$. For a variable, both sides are the same equality of the same sort, so the claim is trivial.
By Definition 1.9, the translation $u(e(\boldsymbol t))$ of an operation application $e(t_1,\ldots,t_m)$ is a nested binding term that evaluates all $u(t_i)$ first and then evaluates $\tau_e$. Its value graph is interderivable with

```math
\exists\boldsymbol z\,
\left(\bigwedge_i E_{u(t_i)}(\boldsymbol x,z_i)
 \wedge E_{\tau_e}(\boldsymbol z,y)\right)
```

Indeed, one extracts witnesses sequentially from the nested existential quantifications and reintroduces them in the reverse direction using the same witnesses. Applying the induction hypothesis to each argument together with $u(G_e)=E_{\tau_e}$ makes the formula above interderivable with $u(E_{e(\boldsymbol t)})$ (the same argument holds for an empty argument tuple).
For an existing binding term, renaming the bound variable to avoid capture and applying the induction hypothesis gives

```math
\begin{aligned}
E_{u(\mathrm{let}\ z=a\ \mathrm{in}\ b)}
 &=\exists z\,(E_{u(a)}\wedge E_{u(b)})\\
 &\dashv\vdash\exists z\,(u(E_a)\wedge u(E_b))\\
 &=u(E_{\mathrm{let}\ z=a\ \mathrm{in}\ b})
\end{aligned}
```

Existentially quantifying the output variable on both sides immediately yields the interderivability of definedness $\mathrm{Def}_{u(t)}\dashv\vdash u(\mathrm{Def}_t)$.

**2. Atomic cases of composition comparison and identity comparison.**
We check composition comparison $(v\circ u)(\varphi)\dashv\vdash v(u(\varphi))$ on atomic formulas. Variable equalities map to the same equality on both sides; relations $r$ and domains $D_p$ map by definition to $v(u(r))$ and $v(u(D_p))$ respectively. For a graph atomic formula $G_e$, the translation $E_{v(\tau_e^u)}$ in the candidate composite and the iterated translation $v(E_{\tau_e^u})$ are interderivable by applying the graph comparison of Step 1 to $v$ and the term $\tau_e^u$.

For identity comparison $\mathrm{id}(\varphi)\dashv\vdash\varphi$, the translation of a graph atomic formula $G_e(\boldsymbol x,y)$ is $E_{e(\boldsymbol x)}(\boldsymbol x,y)$, which is interderivable with $G_e(\boldsymbol x,y)$ by equality-substituting the witnesses of the equalities in the expansion of Equation (1.3) and applying existential elimination. All other atomic formulas are unchanged by the identity translation.

**3. Congruence with respect to logical connectives.**
Interderivability is a congruence for all positive logical connectives: for conjunction combine the derivations of each component; for disjunction derive on each branch and apply disjunction elimination; for existential quantification extract a witness, derive in the extended context, and reintroduce the same witness; and $\top,\bot$ are unchanged. Repeating this congruence along the syntax tree of a formula extends composition comparison and identity comparison from the atomic cases of Step 2 to all positive formulas.

**4. Compatibility with equality of interpretations.**
That $u,u'$ satisfy the equality condition of Definition 1.9 means that their sort maps agree and the translations of all atomic graph, relation, and domain formulas are interderivable. Hence the same congruence induction as in Step 3 yields $u(\varphi)\dashv\vdash u'(\varphi)$ for every positive formula $\varphi$. Applying this to $\varphi=E_t$ and combining on both sides with the graph comparisons $E_{u(t)}\dashv\vdash u(E_t)$ and $E_{u'(t)}\dashv\vdash u'(E_t)$ of Step 1 yields $E_{u(t)}\dashv\vdash E_{u'(t)}$. □

With these preparations we can prove that theories and their interpretations form a category.

**Proposition A.4 (The category of theories).**
The candidate composite of Definition 1.9 satisfies the conditions of a theory interpretation, and equality of interpretations is preserved under composition on both sides. Identifying equivalent interpretations, identity interpretations and composition satisfy the unit and associativity laws, defining the category $\mathbf{Th}$ of theories.

**Proof.**
**1. Candidate composites and identities are interpretations.**
For the candidate composite $v\circ u$, the term assigned to a total operation (or quantity) is $v(\tau_f^u)$. Translating the totality derivation $\top\vdash\mathrm{Def}_{\tau_f^u}$ of $u$ along $v$ via Proposition A.2 yields $\top\vdash v(\mathrm{Def}_{\tau_f^u})$, and Lemma A.3 moves the right-hand side to $\mathrm{Def}_{v(\tau_f^u)}$, so the composite term satisfies totality. Similarly, for a partial operation $p$, translating the derivation $\delta_p^u\dashv\vdash\mathrm{Def}_{\tau_p^u}$ of $u$ via Proposition A.2 and applying Lemma A.3 yields $v(\delta_p^u)\dashv\vdash\mathrm{Def}_{v(\tau_p^u)}$. Likewise, translating the $u$-translated derivation of each required Law along $v$ via Proposition A.2 yields $v(u(\iota_\ell))\vdash v(u(\chi_\ell))$, and applying composition comparison from Lemma A.3 together with cut gives $(v\circ u)(\iota_\ell)\vdash(v\circ u)(\chi_\ell)$. Hence the candidate composite satisfies all conditions of an interpretation. That the candidate identity is an interpretation follows directly from the original required Laws and graph structural axioms.

**2. Equivalence relation and independence of representatives.**
Reflexivity, symmetry, and transitivity of equality of interpretations follow from the corresponding properties of interderivability. When replacing the inner representative $u$ by an equivalent $u'$ in $v\circ u$, translate the interderivabilities of atomic formulas between $u$ and $u'$ along $v$ using Proposition A.2 and pass to the composite value graphs via Lemma A.3. When replacing the outer representative $v$ by an equivalent $v'$, apply the final claim of Lemma A.3 to the relation formulas, domain formulas, and graphs of operation terms of $u$. Thus the equivalence class of the composite does not depend on the choice of representatives on either side.

**3. Unit laws.**
For composition with the identity interpretation, apply identity comparison from Lemma A.3 directly to relation and domain formulas. For operation graphs, left composition with the identity yields
$E_{\mathrm{id}(\tau_e^u)}\dashv\vdash\mathrm{id}(E_{\tau_e^u})\dashv\vdash E_{\tau_e^u}$
by the graph comparison and identity comparison of Lemma A.3. Right composition with the identity yields
$E_{u(e(\boldsymbol x))}\dashv\vdash u(E_{e(\boldsymbol x)})\dashv\vdash u(G_e)=E_{\tau_e^u}$
(using the translation along $u$ via Proposition A.2 of the derivation of $E_{e(\boldsymbol x)}\dashv\vdash G_e$ for the second comparison). Since the sort maps also agree, both left and right unit laws hold.

**4. Associativity.**
For the composition of three interpretations $u,v,w$, both parenthesizations of relation and domain formulas are interderivable with $w(v(u(r)))$ and $w(v(u(D_p)))$ respectively by formula composition comparison in Lemma A.3. For the two parenthesizations of operation graphs, graph comparison and formula composition comparison in Lemma A.3 yield

```math
\begin{aligned}
E_{(w\circ v)(\tau_e^u)}
 &\dashv\vdash (w\circ v)(E_{\tau_e^u})
 \dashv\vdash w(v(E_{\tau_e^u})),\\
E_{w(v(\tau_e^u))}
 &\dashv\vdash w(E_{v(\tau_e^u)})
 \dashv\vdash w(v(E_{\tau_e^u}))
\end{aligned}
```

(in the second interderivability of the second line, we translate the graph-comparison derivation for $v$ along $w$ using Proposition A.2). The sort maps also agree by associativity of function composition. Thus both composites are equal as morphisms of Definition 1.9, establishing the category $\mathbf{Th}$ of theories. □

[Chapter 1](../ch01-atoms-laws-theories/) · [Overview](../)
