---
layout: research.njk
lang: en
navSection: aat
monographLayout: true
katex: true
title: "Common Notation — AAT Monograph (SHIGURE)"
heading: "Common Notation"
eyebrow: "Front Matter · Common Notation"
abstract: "Set-theoretic and universe conventions, master symbol tables across Parts I–VII and Appendices A–E, and chapter-by-chapter disambiguation rules for the SHIGURE monograph."
description: "Common notation, set-theoretic conventions, and symbol reference tables for the Algebraic Architecture Theory (AAT / SHIGURE) monograph."
order: 102
llmsLabel: "AAT Common Notation (EN)"
sourcePath: "docs/aat/algebraic_geometric_theory/notation.md"
---

Throughout this monograph, we assume standard facts about sets, maps, algebra, and category theory. The foundational set-theoretic and universe conventions are as follows:

- We fix one universe of small sets, and use one larger universe when forming the category of all small sets.
- Every carrier, family of declarations, and family of Laws is a small set. Finiteness is imposed on the length of formulas and the arity of each operation; whenever finiteness of an entire family is required, it is stated explicitly among the hypotheses of the proposition. Empty carriers are permitted.
- Sets and their subsets are compared extensionally, and maps are compared by pointwise equality.
- The set-theoretic foundation includes the Axiom of Choice, which is used for choosing representatives of carriers, lifting free generators, and choosing bases. Note that countable dependent choice suffices for recursive lifts in countable towers and exactness of products, and for inverse limits of finite sets we explicitly cite compactness via the Boolean Prime Ideal Theorem in Chapter 13. These non-constructive principles are kept strictly distinct from constructive finite-computation claims.

Local symbols are used within the scope specified in each setting, theorem, or example—for instance, a vertex name $p$ in a concrete example refers to the vertex declared in that example. Below we summarize the main symbols of Parts I–V, Part VI, and Part VII in tables, followed by chapter-by-chapter disambiguation conventions.

## Main Symbols of Parts I–V

| Symbol | Meaning | Definition |
| --- | --- | --- |
| $\Sigma$, $S$ | Signature and set of sorts | [1.2](../ch01-atoms-laws-theories/#12-declarations-of-sorts-operations-relations-partial-operations-and-quantities) |
| $\mathcal P$, $\mathbb T$ | Named raw presentation and the theory it specifies | [1.4](../ch01-atoms-laws-theories/#14-presentations-substitutions-and-morphisms-of-theories) |
| $\mathrm{At}_{\mathrm{dec}}(\mathcal P)$, $\mathrm{At}_{\mathrm{val}}(A)$ | Atoms of declarations and formula occurrences, and Atoms of evaluated facts | [1.1](../ch01-atoms-laws-theories/#11-common-atom-vocabulary-and-individual-atoms) |
| $\Gamma=(x_i:s_i)_{i=1}^n$ | Finite variable context | [1.3](../ch01-atoms-laws-theories/#13-law-inputs-formulas-evaluation-and-satisfaction) |
| $X_s(A)$ | Carrier of sort $s$ in a structure | [1.2](../ch01-atoms-laws-theories/#12-declarations-of-sorts-operations-relations-partial-operations-and-quantities) |
| $X_\Gamma(A)$ | Cartesian product of carriers corresponding to a variable context | [1.3](../ch01-atoms-laws-theories/#13-law-inputs-formulas-evaluation-and-satisfaction) |
| $D_p^A$, $G_p^A$ | Domain and graph of a partial operation | [1.2](../ch01-atoms-laws-theories/#12-declarations-of-sorts-operations-relations-partial-operations-and-quantities) |
| $\mathrm{Def}_t$, $E_t(\boldsymbol x,y)$ | Positive formulas expressing definedness and value of a term | [1.3](../ch01-atoms-laws-theories/#13-law-inputs-formulas-evaluation-and-satisfaction) |
| $\mathrm{ev}_A(t,\gamma)$ | Partial evaluation of a term at input $\gamma$ | [1.3](../ch01-atoms-laws-theories/#13-law-inputs-formulas-evaluation-and-satisfaction) |
| $I_\ell^A$, $J_\ell^A$, $\rho_{\ell,A}$ | Input set of a Law, inputs where both sides evaluate, and ring-valued residual | [1.3](../ch01-atoms-laws-theories/#13-law-inputs-formulas-evaluation-and-satisfaction) |
| $\theta$, $D_{\theta,A}$, $\theta_A$ | Term substitution, inputs where all components evaluate, and its evaluation map | [1.4](../ch01-atoms-laws-theories/#14-presentations-substitutions-and-morphisms-of-theories) |
| $\mathbf{Th}$ | Category of theories and theory interpretations identified up to mutual derivability | [1.4](../ch01-atoms-laws-theories/#14-presentations-substitutions-and-morphisms-of-theories), [Appendix A](../appendix-a-positive-logic/#a3-translation-and-derivations) |
| $\mathrm{Str}_\Sigma$, $\mathcal A_{\mathbb T}$ | Category of structures and semantic category of models satisfying mandatory Laws | [2.1–2.2](../ch02-models-and-morphisms/#21-structures-with-states-operations-and-relations) |
| $\mathcal A_{\mathbb T;M_0}$ | Semantic category with interpretation of a subsignature fixed and morphisms on its sorts set to the identity | [2.2](../ch02-models-and-morphisms/#22-models-satisfying-laws-and-observations) |
| $u:\mathbb T\to\mathbb T'$, $u^*$ | Theory interpretation and the induced contravariant pullback of models | [2.3](../ch02-models-and-morphisms/#23-structure-preserving-morphisms-and-theory-interpretations) |
| $\mathcal A_{\mathrm{tot}}$ | Total category in which both theories and models vary | [2.3](../ch02-models-and-morphisms/#23-structure-preserving-morphisms-and-theory-interpretations) |
| $o_A:X_s(A)\to O$ | Observation of states of a specified sort | [1.5](../ch01-atoms-laws-theories/#15-observations-and-readings) |
| $\mathbf{Lens}$, $\mathbf{Prot}(\mathcal E,O)$ | Category of total lenses, and category of protocols with fixed execution category and observation | [2.5](../ch02-models-and-morphisms/#25-construction-and-recovery-from-independent-semantics) |
| $U$, $\mathcal A(U)$, $A\vert_U$ | Declaration context, its category of models, and restriction | [3.1–3.2](../ch03-contexts-and-local-models/#31-dependency-closed-contexts-and-supports-of-laws) |
| $\mathrm{Ctx}(\mathcal P)$ | Category of declaration contexts and inclusion morphisms | [3.1](../ch03-contexts-and-local-models/#31-dependency-closed-contexts-and-supports-of-laws) |
| $\mathrm{Supp}(t)$, $\mathrm{Supp}(\varphi)$, $\mathrm{Supp}(\ell)$ | Declaration support needed to read a term, formula, or Law together with its input context | [3.1](../ch03-contexts-and-local-models/#31-dependency-closed-contexts-and-supports-of-laws) |
| $\mathrm{Match}((U_i),\mathcal A)$ | Category of strictly compatible local models and local morphisms over a declaration cover | [3.3](../ch03-contexts-and-local-models/#33-covers-and-locally-compatible-data) |
| $K_s$, $Q_s=R^{m_s}/K_s$ | Kernel and quotient module of a module with generators | [3.3](../ch03-contexts-and-local-models/#application-to-modules-with-generators) |
| $k$, $R$, $\sigma$ | Base ring, commutative coefficient algebra, and coefficient realization scheme | [4.1](../ch04-coefficient-realizations/#41-primitive-realization-data-and-functors-along-coefficients) |
| $\mathcal A_{\mathbb T,\sigma}(U,R)$ | Semantic category of realizations for a specified declaration context and coefficient ring | [4.1](../ch04-coefficient-realizations/#41-primitive-realization-data-and-functors-along-coefficients) |
| $C_R(X)$, $\underline X_R$ | Copying coalgebra and scheme family preserving set-theoretic states | [4.2](../ch04-coefficient-realizations/#42-coalgebras-preserving-copying-and-discarding) |
| $F=(F_x)$, $P_F$ | Input-wise finite support and its coefficient chart | [4.3](../ch04-coefficient-realizations/#43-infinite-carriers-and-totality) |
| $M_R=M\otimes_kR$, $\iota_{M,R}$ | Tensor realization of a module and comparison map from the copying coalgebra | [4.4](../ch04-coefficient-realizations/#44-tensor-realizations-of-modules-and-comparison) |
| $S$, $D_j(S)$, $E_\ell(S)$ | Fixed structure, domain of a quantity, and fixed Law inputs (here $S$ is distinct from the set of sorts) | [5.1](../ch05-quantities-and-law-geometry/#51-quantity-models-over-a-fixed-structure) |
| $\mathrm{QMod}_S(R)$ | Quantity-and-Law models defined from functions and satisfaction of the original formulas | [5.1](../ch05-quantities-and-law-geometry/#51-quantity-models-over-a-fixed-structure) |
| $Q_S$, $A_S$, $\rho_\ell$, $I_S$ | Free module of quantity coordinates, polynomial ring, universal residual, and residual-generated ideal | [5.2](../ch05-quantities-and-law-geometry/#52-universal-quantities-residuals-and-generated-ideals) |
| $X_S$, $M_S$ | Ambient space of quantities and lawful locus | [5.2–5.3](../ch05-quantities-and-law-geometry/#53-representability-and-recovery-of-ordinary-affine-geometry) |
| $\phi_h$, $M(h)$, $Z_h$ | Coordinate ring morphism along a structure morphism, pullback of quantity models, and correspondence space of agreeing quantities | [5.4](../ch05-quantities-and-law-geometry/#54-structure-morphisms-and-pullback-of-quantities) |
| $E_F$, $E=\mathop{\mathrm{colim}}_F E_F$ | Extension for each finite monomial support and colimit functor of all extensions | [5.5](../ch05-quantities-and-law-geometry/#55-coefficient-extension-of-residuals) |
| $\mathcal M$, $\mathrm{Real}_{\boldsymbol n}$ | Family of isomorphism groupoids of realizations, and family of finite locally free realizations by rank | [6.1](../ch06-families-and-moduli/#61-families-of-coefficient-realizations-and-isomorphisms) |
| $E_s$, $\pi_s$, $\mathrm{Mark}_{\boldsymbol m,\boldsymbol n}$ | Module sheaf, surjection from named generators, and isomorphism classes of marked realizations | [6.2](../ch06-families-and-moduli/#62-generators-and-basis-charts) |
| $U_I$, $M_{\boldsymbol m,\boldsymbol n}$ | Chart where chosen generators form a basis, and the glued scheme | [6.2–6.3](../ch06-families-and-moduli/#63-gluing-charts-and-the-universal-realization) |
| $X_{\boldsymbol n}$, $G_{\boldsymbol n}$, $P_E$ | Scheme of framed operation coefficients, change-of-basis group, and frame torsor | [6.4](../ch06-families-and-moduli/#64-frames-automorphisms-and-quotient-stacks) |
| $\mathcal B_\sigma$, $Q$, $I$, $\mathcal C$, $\mathcal L$ | Structure stack prior to adding quantities, quantity-type module, Law ideal on the flat fppf site, quotient algebra, and relative $\mathrm{Spec}$ of quantity-and-Law models | [6.5](../ch06-families-and-moduli/#65-relative-spec-and-conditions-for-representability) |
| $\mathbf T_\sigma$, $\boldsymbol U$, $\mathrm{Ctx}(\mathbf T_\sigma)$ | Theories and interpretations permitted by scheme $\sigma$, context family preserving translation/derivation support, and its category of inclusions | [7.1](../ch07-semantic-changes-and-composition/#71-morphisms-preserving-operations-and-observations) |
| $\mathcal C$, $s,t$, $N_n$ | Groupoid of all semantics-preserving morphisms and commutative isomorphisms, source/target, and nerve of composable morphisms | [7.3–7.4](../ch07-semantic-changes-and-composition/#73-the-functor-of-all-changes-and-comparison-presentations) |
| $\mathcal P_{01,u}$, $H_s$, $\mathrm{Cmp}_\sigma$ | Comparison presentation, state-map declaration, and mixed-interpretation groupoid reading endpoint object conditions and arbitrary admissible maps separately | [7.3](../ch07-semantic-changes-and-composition/#73-the-functor-of-all-changes-and-comparison-presentations) |
| $H$, $\mathrm{Syn}_H$, $\mathrm{Adm}_H=\mathcal C_H$ | Admissible rule with type/domain/interpretation/comparison, syntactic candidates, and independently defined groupoid of admissible changes | [8.1–8.2](../ch08-constrained-changes-and-completions/#81-syntax-semantics-and-identification-of-admissibility-rules) |
| $H_{\mathrm{poly}}$, $n_{v,s}$ | Rule generating bounded-degree polynomials and matrices, and rank per vertex and sort | [8.2](../ch08-constrained-changes-and-completions/#82-candidate-generation-and-constrained-change-families) |
| $\widehat{\mathcal C}_H$, $\mathcal B^{\partial}_{a,H}$ | Presentation carrying original record and isomorphism-transported change, and fiber retaining identification of the chosen endpoint with $a$ | [8.2](../ch08-constrained-changes-and-completions/#82-candidate-generation-and-constrained-change-families) |
| $E$, $\widetilde v$, $V\hookrightarrow E$, $\mathcal F^{\partial}_{a,H,V}$ | Evaluation functor, evaluation also reading the fixed identification, evaluation condition, and constrained change family with source or target fixed via $\partial=s,t$ | [8.2](../ch08-constrained-changes-and-completions/#82-candidate-generation-and-constrained-change-families) |
| $J$, $K_{\mathrm{fix}}$, $d$, $\alpha$ | Diagram shape, fixed subcategory, fixed diagram, and its trivialization | [8.3](../ch08-constrained-changes-and-completions/#83-completions-preserving-fixed-diagrams-and-trivializations) |
| $\mathcal D_{J,K_{\mathrm{fix}},d}$, $\mathrm{Path}_{H,n}$ | Space of completions of a fixed diagram, and paths of admissible one-step changes | [8.3–8.4](../ch08-constrained-changes-and-completions/#83-completions-preserving-fixed-diagrams-and-trivializations) |
| $\mathrm{Tr}(h,D)$, $m$ | Space of transfers from a specified domain, and a transfer satisfying $hm=\iota_D$ | [8.5](../ch08-constrained-changes-and-completions/#85-state-transport-and-lifting-of-operation-domains) |
| $\mathrm{Con}(S,T)$, $\mathscr R$, $\equiv_{\mathscr R}$, $\approx_o$ | Lattice of operation congruences, identification request, generated congruence, and observational equivalence across all operation words | [9.1](../ch09-quotients-symmetry-and-lifts/#91-operational-congruences-and-observational-equivalence) |
| $q,s,N$ | Quotient preserving operations and observations, preserving section, and preserving idempotent $N=sq$ | [9.3](../ch09-quotients-symmetry-and-lifts/#93-preserving-sections-idempotents-and-splittings) |
| $\mathrm{Hol}_j$, $\mathrm{Lift}(g)$, $K$ | Holonomy group at a root, all lifts of a visible change, and vertical change group | [9.4](../ch09-quotients-symmetry-and-lifts/#94-holonomy-and-centralizers) |
| $G_{\mathrm{chg}}\to G_{\mathrm{vis}}$, $G_{\mathrm{lift}}$ | Projection from the full change group to the visible group, and its image | [9.5](../ch09-quotients-symmetry-and-lifts/#95-lift-fibers-and-coherence-of-choices) |
| $\mathrm{Desc}$, $\theta_{ij},\eta_{ab},\Xi$ | Descent category, context and coefficient identifications, and two-way interchange isomorphism | [10.1–10.3](../ch10-descent-of-realizations-and-changes/#101-descent-in-the-context-and-coefficient-directions) |
| $K,P=K_{\mathrm{fix}},E_0,\mathsf E,S$ | Typed cell presentation, fixed part, always-admissible edges, candidate edges, and admissible scope | [11.1–11.2](../ch11-ariadne-relative-repairs/#111-primitive-operations-projection-kernels-and-fixed-parts) |
| $A_v,\rho_e,\delta,d^0,d^1,d^2$ | Kernel of projection on fiber automorphisms, kernel transport, actual defect, and cell differentials | [11.1](../ch11-ariadne-relative-repairs/#111-primitive-operations-projection-kernels-and-fixed-parts) |
| $C_S^\bullet,\mathscr R_S(K),\Omega,\omega$ | Scoped relative complex, repair groupoid, and integration obstruction group and designated class of local proposals | [11.2–11.3](../ch11-ariadne-relative-repairs/#112-scoped-repairs-and-cohomological-classification) |
| $\mathcal I_i,R_i,N_i,s_i,\mathrm{Glue}_S$ | Local representation constructed once and reused across all admissible scopes, public relation, internal kernel, reconstruction section, and exact composition | [11.4](../ch11-ariadne-relative-repairs/#114-once-only-local-generation-across-all-scopes-and-strict-assembly) |
| $\mathsf O,o,B_e,\mathsf R_S,\mathcal H_o$ | Cokernel of always-admissible corrections, demand class, candidate maps, image of admissible scope, and support family of dual witnesses | [11.5](../ch11-ariadne-relative-repairs/#115-feasibility-impossibility-witnesses-and-minimal-scopes) |
| $C_U(S),\mathop{\mathrm{Pair}}\nolimits(A_w)$ | Shared relation with internal candidates eliminated, and contractible groupoid arising from subdivision | [11.6–11.8](../ch11-ariadne-relative-repairs/#116-presentation-comparison-internal-replacement-and-contextual-equivalence) |
| $R'\to R,M,L_{A/k},\mathrm{ob}$ | Square-zero extension, its kernel, cotangent complex, and obstruction to lifting relative to fixed data | [12.1–12.2](../ch12-deformations-and-obstructions/#121-objects-of-deformation-and-fixed-data) |
| $M_{\mathrm{sem}},Q_E,\Phi,\beta$ | Relation quotient of repair words, equation-generated quotient $O_E/I_{\mathrm{Ob}}^E$, coefficient isomorphism, and correspondence between concrete state and equation lifts | [12.4](../ch12-deformations-and-obstructions/#124-gluing-local-lifts-and-semantic-comparison) |
| $B,I_1,I_2,\mathop{\mathrm{Tor}}\nolimits$ | Common ambient ring, two residual ideals, and cohomology of derived intersection | [12.5](../ch12-deformations-and-obstructions/#125-derived-intersections-of-multiple-laws-and-tor) |
| $D_n,R\!\lim D_n,\lim^1$ | Tower of raw correction complexes, its derived inverse limit, and derived functor carrying additional compatibility obstructions | [13.3](../ch13-fragments-and-globalization/#133-derived-inverse-limits-and-additional-obstructions) |
| $B_b,\chi_{b,u}$, $e_!,e^*$ | Comparison of coefficient change and theory pullback, and transport along a complete raw correspondence with inverse restriction | [14.1–14.3](../ch14-transport-along-readings/#141-theory-pullback-and-coefficient-realizations-readings-and-atom-observations) |
| $L_u,R_u,\alpha:D\Rightarrow V$ | Adjoint transport and restriction, and generated mate connecting two paths | [15.1](../ch15-generated-comparisons/#151-two-paths-and-canonical-comparison) |
| $\mathrm{Kar}(\mathcal E),(X,e),(Y,d),\beta$ | Category of images of idempotents, and normalized comparison | [15.2](../ch15-generated-comparisons/#152-idempotent-normalization-and-images) |
| $r:G\to Q,\Gamma,\Delta,L$ | Map from endpoint change group of concrete comparison to image change group, compatible subgroup, and kernel of restriction homomorphism | [15.4–15.5](../ch15-generated-comparisons/#154-preservation-reflection-and-lifts) |
| $S,q,\lambda_\ell,K_a,D_q,\Lambda$ | Finite Source, reading, Law-value readout, visible cells of a label, diagnostic complex, and diagnostic coefficients | [16.1](../ch16-diagnostic-families/#161-designated-repair-problems-and-diagnostic-complexes-from-law-evaluation) |
| $\mathrm{Cone}(F),J(f),\delta$ | Mapping cone of a comparison, dimension pair of degree-1 kernel and cokernel, and cancellation map in the six-term sequence | [16.2](../ch16-diagnostic-families/#162-kernels-cokernels-mapping-cones-and-composition) |
| $\Phi_c,\Gamma_e,\Psi_F,G,P,L_\bullet,\mathscr R,\tau$ | Cell lift, pushforward coefficients and their complex, degenerate subcomplex, and fiber-compatible space with connecting morphism | [16.3](../ch16-diagnostic-families/#163-decomposition-by-coefficients-fibers-and-local-gluing) |
| $Z_{\sigma,\ell},\mathscr D_B,\mathscr D_{\mathrm{sp}}$ | Finite root scheme per support and diagnostic family from pushforward of a constant étale sheaf; scalar-readout $\mathscr D_B$ is the rank-1 case of spectral $\mathscr D_{\mathrm{sp}}$ from characteristic polynomials of raw endomorphisms | [16.4](../ch16-diagnostic-families/#164-realization-families-and-value-coalescence), Construction 16.31, Theorem 16.32, [Appendix D (D.5–D.6)](../appendix-d-finite-roots-and-stalks/#d5-general-monic-polynomials-and-spectral-roots) |
| $M,g,[g],\mathrm{diag}(g)$ | Raw relation quotient, actual mismatch, and designated actual obstruction with its diagnostic class | [16.5](../ch16-diagnostic-families/#165-comparison-of-actual-obstructions-and-zero-reflection) |
| $D^\vee,\Delta_n,\mathcal H^n,h(g)$ | Dual chains, Laplacian, harmonic space, and harmonic projection of a designated cocycle | [16.6](../ch16-diagnostic-families/#166-dual-evaluation-and-readout-via-finite-hilbert-complexes) |

## Symbols of Part VI: Observation and Necessary Information

We distinguish the input realization family $\mathcal U$ from a declaration context $U$; this convention is also used in the reconstruction of Chapter 22. Likewise, $s$ denotes a known-information value while $\partial=s,t$ specifies the fixed endpoint of a change; they are distinguished by type and usage.

| Symbol | Meaning | Definition |
| --- | --- | --- |
| $\mathcal E,E_s,\mathscr R_s,\theta^{\min}$ | Raw occurrence system, occurrences per sort, identification requests, and minimal functional closure | [17.1](../ch17-occurrence-identity/#171-primitive-occurrences-and-functional-identification) |
| $\mathcal V,\approx_{\mathcal V},p_s,a_s,\kappa_s(\theta)$ | Usage contexts, contextual equivalence, initial readout, auxiliary attribute, and its minimal codomain cardinality | [17.2–17.3](../ch17-occurrence-identity/#173-minimal-value-ranges-of-auxiliary-attributes) |
| $P,\Xi,\operatorname{Comp}(P),\operatorname{Val}_P$ | Partial presentation, named unobserved slots, structural completions, and supervaluation over nonempty completions | [18.1–18.2](../ch18-partial-presentations/#181-named-slots-and-completion-fibers) |
| $E,U,G,Q,E_{A,A'}$ | Existence and uniqueness per completion, unique solution common to all completions, uniqueness of common solution set, and slots separating distinct outputs | [18.3](../ch18-partial-presentations/#183-quantification-of-solutions-and-required-slots) |
| $\iota:A_0\hookrightarrow A,\ r:S_F\to S_C$ | Full substructure inclusion, and restriction from global to local repairs | [18.4–18.5](../ch18-partial-presentations/#184-open-carrier-domains-and-local-exhaustiveness) |
| $P_1\hookleftarrow P_0\hookrightarrow P_2,\operatorname{Cone}(\Delta)$ | Revision span of partial presentations, and invalidation cone generated from supports of structural constraints | [19.1–19.2](../ch19-observation-revision/#192-invalidation-cones-from-structural-constraints) |
| $P_{\mathrm{op}},P_{\mathrm{rhs}},UMV=D$ | Operator-determining presentation, right-hand-side presentation, and Smith normal form retained under revision | [19.3](../ch19-observation-revision/#193-repair-computation-separating-operator-and-right-hand-side) |
| $P_\alpha,T_S,\mathcal B_v,E_A$ | Multi-source presentations, presentation with adopted candidates, completions contradicting the desired conclusion, and candidate records eliminating them | [19.4–19.5](../ch19-observation-revision/#195-minimal-items-sustaining-a-conclusion-after-verification) |
| $\mathcal X_s\to\mathcal U,\ w_j,s_j,\ q:\mathcal U\to B$ | Family marked by states, evaluation words and sections, and observation of a realization family | [20.1](../ch20-observation-sufficiency/#201-from-state-observations-and-law-readouts-to-observations-on-families-of-realizations) |
| $\eta,s,U_s,U_{s,b}$ | Known information, its value, restricted input, and observation fiber | [20.2](../ch20-observation-sufficiency/#202-known-information-observation-fibers-and-output-sufficiency) |
| $p:\mathcal F\to\mathcal U,\ C_b,\mathrm{Valid}(u,c)$ | Solution family across all sources, common candidate type, and validity relation | [20.2–20.3](../ch20-observation-sufficiency/#203-common-candidates-and-solution-selection) |
| $a(\tau),E(\tau),V(\tau),T_\tau,\beta_{\tau,c}$ | Realization of input morphism, transport of evaluation target and passing values, and record transport with endpoint comparison for variable rules | [20.2, Construction 20.5](../ch20-observation-sufficiency/#202-known-information-observation-fibers-and-output-sufficiency) |
| $G_{(J)},R_T,R_V,F_{R,A}$ | Stabilizer of observation points, partition of values and charts, and diagnostic comparison of coarsening | [20.4–20.5](../ch20-observation-sufficiency/#205-safe-resolutions-and-the-three-selection-problems) |
| $\Omega_H,r_i,e_i,\phi_i$ | Candidate set of admissible changes, local public readout, local evaluation, and linear factorization on the actual image | [20.9](../ch20-observation-sufficiency/#209-local-visibility-across-all-admissible-changes) |
| $F_i,M_{\mathrm{pub}},M_{\mathrm{eq}},H,Q$ | Local solutions, family matched by public values, family with agreeing actual shared values, and matrices of shared differences and public readouts | [20.10](../ch20-observation-sufficiency/#2010-publicly-shared-values-and-gluing-of-solutions) |
| $\Pi_0,E_b$ | Candidate set of additional public readouts, and set of candidates eliminating a failing instance | [20.11](../ch20-observation-sufficiency/#2011-minimal-public-completion-and-concrete-examples-of-insufficiency) |
| $P_S,P_{\mathrm{in}},Y,D_S,B_{\mathrm{in}},b_0$ | Correction space, unknown-input space, defect space, and correction equation generated from the same repair problem | [21.1](../ch21-repair-and-observation/#211-correction-equations-from-actual-operations) |
| $\pi_S,o_S,A_S$ | Quotient map modulo correction image, designated residual obstruction, and obstruction map in the input direction | [21.2](../ch21-repair-and-observation/#212-residual-obstruction-and-dual-observation) |
| $L,F_s,N,O_J,\lambda_j,m_C$ | Linear known information, its fiber and kernel, query evaluation, and optimal number of additional queries | [21.3–21.4](../ch21-repair-and-observation/#213-sufficiency-conditioned-on-known-information) |
| $\Gamma_D,\omega_D,d_i$ | Presentation of cokernel of integer corrections, map reading free and torsion obstructions, and invariant factors | [21.12](../ch21-repair-and-observation/#2112-free-obstructions-and-congruence-obstructions-via-invariant-factors) |
| $K,a,D_K,b_K,B^{(K)}$ | Set of actually overwritten edges, concrete replacement values, and post-overwrite repair equation | [21.13](../ch21-repair-and-observation/#2113-translation-corrections-and-concrete-overwrite-replacements) |
| $\operatorname{Solv}_S,w(S),m(S)$ | Set of inputs solvable within admissible scope, scope cost, and static minimal observation cost | [21.14](../ch21-repair-and-observation/#2114-joint-optimization-of-admissible-scope-and-observation-cost) |

## Symbols of Part VII: Reconstruction and Finite Determination

| Symbol | Meaning | Definition |
| --- | --- | --- |
| $\Lambda_X,\mathcal L_{\mathbb T},N,\mathsf{Asm}$ | Raw items, category of compatible local tables, reading functor, and assembly functor | [22.1–22.2](../ch22-reconstruction-from-local-models/#221-primitive-readings-and-local-models) |
| $\mathcal L_{\mathbb T,\sigma}(R),N_\sigma,\mathsf{Asm}_\sigma$ | Local tables per coefficient scheme, and reading/assembly functors for objects and all morphisms | [22.2](../ch22-reconstruction-from-local-models/#222-assembly-of-objects-and-morphisms) |
| $\mathcal F^{\mathrm{loc}},N_H,\mathsf{Asm}_H$ | Global family of local solutions, and reading/recovery of admissible records | [22.3](../ch22-reconstruction-from-local-models/#223-relative-reconstruction-of-constrained-changes-and-all-repairs) |
| $F,j:\pi_0(G[F])\to\pi_0(G)$ | Finite vertex reading, and connected-component map from induced subgraph to the whole graph | [23.1](../ch23-finite-determination/#231-finite-determination-and-executable-reconstruction) |
| $A,\mathfrak m_a,J,B,r$ | Local ring at basepoint, maximal ideal, eliminated residual ideal, degree bound, and Artin test order | [23.2](../ch23-finite-determination/#232-all-finite-fragments-finite-order-tests-and-global-recovery) |

## Symbols for Designated Repair, Necessary Information, and Finite-Word Reconstruction

| Symbol | Meaning | Definition and Computation |
| --- | --- | --- |
| $F_S:C_S^\bullet\to C_S'^\bullet$ | Map of scoped complexes generated from a comparison of raw operations | Construction 11.20, Theorems 11.21–11.22 |
| $\mathrm{Cone}(F)^n=D^n\oplus C^{n+1}$ | Mapping cone with differential $(y,x)\mapsto(d_Dy+Fx,-d_Cx)$ | Section 16.2, Theorem 16.20 |
| $G=\mathop{\mathrm{im}}\nolimits d^0,\ Z=\ker d^1,\ U=C_S^1$ | Image of re-identifications and closed corrections over the full admissible scope, and coordinates of admissible edges | Theorems 11.23, 21.17 |
| $Q_c,Q_f,q,Z$ | Degree-0 cokernels of the intersection of two regions, their comparison, and intersection image lost in the linear comparison | Theorem 16.25; this $Z$ is defined separately from the closed-correction group |
| $\mathcal N=\mathcal I/\mathcal I^2,\ \partial_{\mathcal U}(s)$ | Law-generated conormal coefficients, and first-order lifting obstruction of a designated section | Theorem 12.13 |
| $T=\mathop{\mathrm{Spec}}\nolimits A,\ K_t=\kappa(t)$ | Space of known structural parameters, and residue field at each point | Setting 21.11 |
| $Q_J=(L,O_J),\ m_{\mathrm{dec}},m_{\mathrm{num}}$ | Matrix of known information and queries, and optimal query counts for decision and numerical correction | Theorems 21.12, 21.15; $Q_J$ is stacked vertically |
| $P_{s,r},Q_{s,r},R_{s,r},O_{s,r}$ | Modules of input/output words of length $\le r$, and reachability and observability maps | Setting 23.7 |
| $N=\sum_s n_s,\ H_s,H_e$ | Total rank, finite Hankel map, and Hankel map with one inserted operation | Theorems 23.9–23.10 |
| $M_{\boldsymbol n}^{\min}$ | Moduli of minimal realizations with surjective reachability and dual observability | Theorem 6.12 |
| $g_n=\det'((d^{n-1})^\top d^{n-1})$ | Torsion-eliminating integer and denominator bound for rational solutions built from a specified integer basis | Lemma C.4, Theorem C.5; empty product of nonzero eigenvalues is $1$ |
| $R_n,t_n,\nu_n$ | Harmonic regulator, order of torsion in integral cohomology, and covolume of the integer lattice | Theorem C.7 |

Here the realization coefficient ring $k$ and the diagnostic coefficient ring $\Lambda$ are specified separately. We also distinguish the transpose $(-)^\top$ with respect to an integer basis from the adjoint $(-)^*$ with respect to a chosen inner product. Finite observation width, length of public words, and cardinality of a query set are distinct quantities.

## Symbols for Multi-Change, Requirement Realization, and Finite Migration

| Symbol | Meaning | Main Reference |
| --- | --- | --- |
| $T,O,\overline B,\mathfrak o_3(v_1,v_2,v_3),U_v$ | Tangent space, lifting obstruction space, mixed obstruction, triple obstruction set, and indeterminacy from pairwise corrections | Theorem 12.16 |
| $g_{ij},\psi_{ij},c_{ijk}$ | Overlap isomorphisms, transport by conjugation, and triple monodromy | Proposition 12.18 |
| $J_t,J_z,\Delta,\operatorname{Fitt}_s(\Omega_{A/B})$ | Jacobian maps for requirement and internal coefficients, invertible minor, and Fitting ideal of relative differentials | Proposition 12.20, Theorem 12.21, Lemma C.11 |
| $r^i,\lambda r^2$ | Restriction to a closed subpresentation, and impossibility witness transported to the whole | Theorem 11.24 |
| $E_{u,v},c_j,V(A)$ | Query set separating distinct outputs, costs, and optimal adaptive worst-case cost | Theorem 21.20 |
| $I_L,W_L,B(N,m,d,d_0)$ | Residual ideal up to word length $L$, safe state scheme, and uniform word-length bound | Theorems 24.3–24.4 |
| $P,\Phi_j,G_L,J_L$ | Universal coefficient ring, pullback of operations, finite-word residual family, and the ideal it generates | [24.3](../ch24-uniform-finiteness/#243-universal-coefficients-and-computable-uniform-word-length) |
| $M,A,\partial_GM,w,b_w(G)$ | Migrated vertices, active connections, boundary edges linking both phases, admissible width, and required resource peak | Setting E.3, Theorem E.4 |
| $\rho_*,d_*,\mathsf B_t,\mathsf S_t,D_t$ | Minimal resource peak, minimal cost under it, tree bags, shared variables, and local minimal-cost tables | Theorems E.5–E.6 |
| $\mathcal P^{\mathrm{fin}}_{H,n}$ | Full subgroupoid of length-$n$ paths using admissible rule $H$ and specified finite types, carriers, and records | Theorem E.6 |

## Notational Conventions and Chapter-by-Chapter Disambiguation

Throughout the monograph, composition of maps is written in the order $(g\circ f)(x)=g(f(x))$. For a theory interpretation $u:\mathbb T\to\mathbb T'$, the pullback of models is written $u^*:\mathcal A_{\mathbb T'}\to\mathcal A_{\mathbb T}$, and restriction of models along an inclusion of declaration contexts $V\subseteq W$ is likewise written as a contravariant functor $\mathcal A(W)\to\mathcal A(V)$.

When specifying coefficients, the base ring is $k$, a commutative $k$-algebra is $R$, the coefficient realization scheme is $\sigma$, and the diagnostic coefficient ring in Part V is $\Lambda$. Raw presentations $\mathcal P$, fixed parts $K_{\mathrm{fix}}$, and evaluation targets $E$ always use distinct symbols. Moreover, the states of a single model, the parameters varying a model, and the changes between models are carried by separate carriers.

For letters reused across multiple chapters, disambiguation is maintained by domain, subscripts, and context as follows:

- **Contexts and sections (Parts I–VII)**: $\Gamma$ denotes a variable context, while $U,V,W$ denote declaration contexts. In geometric sections, $\Gamma(\Omega,\mathcal O)$ denotes the set of sections over an open set $\Omega$. The product presentation $\theta_L$ via a reference view is distinguished from a term substitution $\theta$ by subscript and domain. Likewise, regions $U,V,W$, evaluation conditions $V\subseteq E$, and parameter sets $\mathsf V$ are distinguished by their respective settings.
- **Chapters 4–6 (Coefficient Realizations, Quantities, and Moduli)**:
  - In Chapter 6, a finite set of sorts is written $S_0$, a test scheme is $T$, and a unary operation in concrete examples is $N$.
  - Indexed $E_s$ is a carrier module, $E_\ell(S)$ is a Law input set, and $E_F$ is the scheme representing a residual extension.
  - $J$ denotes the index set of quantities in Chapter 5, whereas $I,J,K$ in Chapter 6 denote chart indices of chosen bases. $J_I$ is the Law ideal of that chart, and $K_s$ is the kernel of a marking (or the index of a chosen sequence in change-of-basis formulas).
  - $Q_s$ is a quotient carrier with generators, while $Q_S,Q_b,Q$ are modules representing quantity types. $K_x$ in Chapter 4 is the finite support of a composite morphism; all are distinguished by domain and subscript.
  - $I_b$ in Chapter 6 is the image ideal under an arbitrary test morphism, distinguished from the module pullback $b^*I$.
- **Chapters 7–9 (Semantics-Preserving Changes, Completions, Quotients, and Lifts)**:
  - The change groupoid $\mathcal C$ from Chapter 7 onward is distinguished by role from the quotient algebra $\mathcal C$ of Chapter 6.
  - In Chapter 8, $H$ is an admissible rule and $H_s$ is a map declaration in a comparison presentation. $V$ in that chapter is a subfunctor representing an evaluation condition, distinct from a declaration context $V$. Also, $D$ in Chapters 7–8 is the ledger state carrier, $D:J\to\mathcal A$ in Chapter 8 is a completion diagram, and $D\hookrightarrow X_0$ in transfer is the transfer domain; they are distinguished by type.
  - In Chapter 9, to distinguish identification requests from the coefficient ring $R$, the former are written $\mathscr R$. A quotient section $s$, the source functor $s$ of the change space, and a sort index $s$ are distinguished by domain.
  - $E$ is the evaluation target in Chapter 8 and the set of named operations in Chapter 9. $J$ in Chapter 8 is a diagram shape and $K_{\mathrm{fix}}$ is its fixed subcategory, while $K$ in Chapter 9 is the vertical change group.
  - The preserving idempotent $N$ in Chapter 9 and the nerve $N_n$ in Chapter 7 are distinguished by subscript and type. In Chapter 9, $r_j$ is the root of connected component $j$, $\omega_v$ is the auxiliary observation at vertex $v$, and $L,M$ in the centralizer $C_L(M)$ denote a group and its subgroup.
- **Chapters 10–13 (Descent, Ariadne, Deformations, and Globalization)**:
  - In Chapter 11, $p,q$ are tower functors, $\pi_i,\pi_{\mathrm{ob}}$ are linear quotient maps, $B_i$ is a vertex correction space, and $B_i^{\mathrm{par}}$ is the parameter coefficient matrix. In the same chapter, $T$ in $S\subseteq T$ is an admissible scope, and $a$ in the reference shift $h\mapsto h-a$ is the difference of reference points.
  - $P$ in Chapter 11 is the fixed part, whereas $P=k[x_1,\ldots,x_n]$ in Chapter 12 is the ambient polynomial ring. $A_v$ in Chapter 11 is the abelian kernel of the projection, whereas $A$ in Chapter 12 is the coordinate ring of a chart.
  - In Theorem 11.24, the local and global admissible correction groups are written $C^1_{C,S_C},C^1_{F,S_F}$, distinct from the fixed part $P$.
  - In Setting 12.15, $V=k^n,J:V\to E,T=\ker J,O=\operatorname{coker}J$ are the ambient tangent space, Jacobian map, tangent space, and obstruction space. In Theorem 12.11, $J$ is an ideal and $T$ is an index subset; they are distinguished by the domain of each section. The basepoint $a:A\to k$ is also distinct from the correction $a_{ij}$ in Proposition 12.18.
  - The triple obstruction set is written $\mathfrak o_3$, distinct from the structure sheaf $\mathcal O$ of Section 12.7. The overlap isomorphism $g_{ij}$ of Proposition 12.18 corresponds to $\theta_{ij}$ of Chapter 10, and conjugation transport on the automorphism sheaf is written $\psi_{ij}$.
  - $S\subseteq\mathsf E$ in Chapter 11 is an admissible scope, while $S_i$ in Chapter 13 is a solution set. $R_i$ in Chapter 11 is a public affine relation, distinct from the coefficient ring $R$. $R_{\mathrm{rep}}(U)$ in Chapter 12 is the relation group of repair words, and $D_n$ in Chapter 13 is a complex, distinguished by type from the domain of a partial operation.
- **Chapters 14–16 (Transport, Normalization, and Diagnostics)**:
  - $\Gamma,\Delta$ in Chapter 15 are subgroups of compatible changes, distinct from variable contexts and from the Laplacian $\Delta_n$ of Chapter 16.
  - In Chapter 16, $S$ is the Source, $L$ is the finite index set of readouts, and $L_\bullet$ is the degenerate subcomplex. In Section 16.3, $G$ is a cell coefficient system, $P$ is its cochain complex, $\Gamma_e$ is the relation graph of edge lifts, and $\mathscr R$ is the compatible subspace of fiber classes. In Section 16.5, $G$ is the actual covering graph and $P=L\times S$ is the raw generator set of actual coefficients; types are respecified in each section. $T$ is the value set of a reading in Section 16.1 and the $H^1$ map of direct comparison in Section 16.3.
  - The subscript $q$ of $D_q$ is a reading. Locally in Theorem 16.25, $q:Q_c\to Q_f$ denotes the comparison map of intersection cokernels. There $Z$ is the image from the intersection, distinguished by domain and subscript from closed corrections $Z=\ker d^1$ (Theorems 11.23, 21.17), degree-$n$ cocycle groups $Z^n$, and root schemes $Z_{\sigma,\ell}$.
  - In Appendix D, pullback along a change of base scheme $B'\to B$ is distinguished from a change of frame on the same carrier; the latter follows the right conjugation action $A\mapsto g^{-1}Ag$ of Equation (6.4).
- **Chapters 17–24 and Appendix E (Identity, Partial Presentations, Observation, Repair, Reconstruction, and Cost)**:
  - $\mathcal E$ in Chapter 17 is a raw occurrence system, distinct from the one-step change groupoid of Appendix E. $\theta$ is a family of equivalence relations on occurrences, and $a_s$ is an auxiliary attribute.
  - $E,U,G,Q$ in Chapter 18 are four logical properties concerning solutions, distinct by definition site from candidate sets $C$, shared-matching matrices $Q$, and groups $G$. The three-valued $?$ denotes undetermined, whereas $\bot_c$ in partial evaluation denotes undefined.
  - $\operatorname{Cone}(\Delta)$ in Chapter 19 is the closure of a coordinate set via constraint supports, distinct from the mapping cone $\mathrm{Cone}(F)$ of a complex in Chapter 16. $P_0$ is the partial presentation preserved in common under revision, and $T$ is a trusted presentation.
  - $N=\ker L$ in Chapter 21 and the reading functor $N$ in Chapter 22 are distinct symbols. The assembly functors of Chapter 22 are written $\mathsf{Asm},\mathsf{Asm}_\sigma,\mathsf{Asm}_H$.
  - $S$ in Chapter 21 is the admissible scope of candidate edges and $P_S$ is the correction space, distinct from a raw presentation $\mathcal P$.
  - In Section 20.10, $H$ is the matrix taking differences of shared coordinates and $Q$ is their linear public readout, distinguished by type and usage from the admissible-rule subscript $H$. In Section 20.11, $Q_J$ is the matrix stacking chosen shared readouts, distinct in domain and role from $Q_J=\binom{L}{O_J}$ in Section 21.6 stacking known information and queries vertically.
  - From Section 21.13 onward, $K\subseteq S$ is the set of edges actually overwritten, distinct from the cell presentation $K$ used in Section 21.1. In integer repair, $N$ is the subgroup in the input direction, computed by specifying a finite generating set.
  - $J$ denotes a small category for diagram completion in Chapter 22 and a residual ideal for Artin testing in Chapter 23; $J_L$ in Chapter 24 is the residual ideal over the universal coefficient ring.
  - Letters for block matrices used in rank computations in Chapter 21 and Hankel tables in Chapter 23 are defined locally within each setting or proof. Blocks and inverses chosen on nonvanishing-minor open sets are for local computation and do not specify a global basis of a realization.
  - $c(\gamma),d(a,b)$ in Appendix E are the cost of a change path and its lower bound, distinct from the cochain differentials $d^i$ of Chapters 11–21 and the fixed diagram $d$.
  - In Appendix E, $V,E$ in $G=(V,E)$ are the sets of vertices and edges, distinct from the one-step change groupoid $\mathcal E$. $B,B_i$ are a single-step migration set and blocks of an ordered partition, while $\mathsf B_t$ is a tree bag. $S$ is a finite state set, and $\mathsf S_t$ are the variables shared between bags. Path length $n$ and admissible rule $H$ are likewise kept distinct.
  - $B_f$ in Section 12.8 is the mixed residual coefficient, $B(N,m,d,d_0)$ in Chapter 24 is the word-length bound, and $\mathsf B_t$ in Appendix E is a tree bag; all are kept distinct in role from $B$ denoting a base ring or base scheme in various chapters.
