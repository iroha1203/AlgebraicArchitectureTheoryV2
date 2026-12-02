import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextSymbols
import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextTranslations

/-! # The written comparison Laws under restriction

The endpoint Law names and all six preservation labels are retained with their
original statements. Both inclusion into a larger selected presentation and
reading into the original presentation use the same term and formula comparisons.
-/

open SHIGURE.DeclarationContext.Selected
open SHIGURE.SemanticChanges.TheoryPresentationData

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ComparisonContext

/-- Equality of typed name maps gives equality of their term actions at the transported indices. -/
private theorem term_of_names_eq {A B : Signature.{u}} {l r : SignatureNames A B} (e : l = r)
    {Γ s} (p : Term A Γ s) : HEq (l.term p) (r.term p) := by cases e; rfl

/-- Equality of typed name maps gives equality of their formula actions at the transported contexts. -/
private theorem formula_of_names_eq {A B : Signature.{u}} {l r : SignatureNames A B} (e : l = r)
    {Γ} (p : Formula A Γ) : HEq (l.formula p) (r.formula p) := by cases e; rfl

/-- Composed name maps retain the tagging of every primitive operation. -/
private theorem operation_comp {A B C : Signature.{u}} (a : SignatureNames A B) (b : SignatureNames B C)
    (op : Operation A) : b.operation (a.operation op) = (composeNames a b).operation op := by cases op <;> rfl

/-- A commuting square of name maps carries a term through its two sides with the same syntax. -/
private theorem term_square {A B C D : Signature.{u}} (l : SignatureNames A B) (r : SignatureNames A C)
    (n : SignatureNames B D) (m : SignatureNames C D) (eqn : composeNames l n = composeNames r m)
    {Γ s} (p : Term A Γ s) : HEq (n.term (l.term p)) (m.term (r.term p)) :=
  (l.term_comp n _ rfl (operation_comp l n) p).trans
    ((term_of_names_eq eqn p).trans (r.term_comp m _ rfl (operation_comp r m) p).symm)

/-- A commuting square of name maps carries a positive formula through its two sides with the same syntax. -/
private theorem formula_square {A B C D : Signature.{u}} (l : SignatureNames A B) (r : SignatureNames A C)
    (n : SignatureNames B D) (m : SignatureNames C D) (eqn : composeNames l n = composeNames r m)
    {Γ} (p : Formula A Γ) : HEq (n.formula (l.formula p)) (m.formula (r.formula p)) :=
  (l.formula_comp n _ rfl (fun _ => rfl) (fun _ => rfl) (operation_comp l n) p).trans
    ((formula_of_names_eq eqn p).trans
      (r.formula_comp m _ rfl (fun _ => rfl) (fun _ => rfl) (operation_comp r m) p).symm)

/-- Free contexts follow either route around a commuting square of sort maps. -/
private theorem list_square {A B C D : Type u} (l : A → B) (r : A → C) (n : B → D) (m : C → D)
    (e : ∀ x, n (l x) = m (r x)) (Γ : List A) : (Γ.map l).map n = (Γ.map r).map m := by
  rw [List.map_map, List.map_map, show n ∘ l = m ∘ r from funext e]

/-- Naming equal retyped terms preserves their common syntax in the destination signature. -/
private theorem named_term_heq {A B : Signature.{u}} (n : SignatureNames A B) {Γ Δ : List A.SortType}
    {s t : A.SortType} (ctx : Γ = Δ) (out : s = t) {p : Term A Γ s} {q : Term A Δ t} (h : HEq p q) :
    HEq (n.term p) (n.term q) := by
  subst Δ t
  cases eq_of_heq h
  rfl

/-- Naming equal retyped formulas preserves their written bodies in the destination signature. -/
private theorem named_formula_heq {A B : Signature.{u}} (n : SignatureNames A B) {Γ Δ : List A.SortType}
    (ctx : Γ = Δ) {p : Formula A Γ} {q : Formula A Δ} (h : HEq p q) : HEq (n.formula p) (n.formula q) := by
  subst Δ
  cases eq_of_heq h
  rfl

/-- Substitution respects transport of its two contexts, result sort, replacement tuple and term. -/
private theorem subst_term_heq {A : Signature.{u}} {G G' D D' : List A.SortType} {s t : A.SortType}
    (hg : G = G') (hd : D = D') (ho : s = t) {θ : Substitution A G D} {φ : Substitution A G' D'}
    {p : Term A G s} {q : Term A G' t} (hp : HEq p q) (hs : HEq θ φ) :
    HEq (p.substitute θ) (q.substitute φ) := by
  subst G' D' t
  cases eq_of_heq hp
  cases eq_of_heq hs
  rfl

/-- Substitution respects transport of both contexts, the replacement tuple and the written formula. -/
private theorem subst_formula_heq {A : Signature.{u}} {G G' D D' : List A.SortType}
    (hg : G = G') (hd : D = D') {θ : Substitution A G D} {φ : Substitution A G' D'}
    {p : Formula A G} {q : Formula A G'} (hp : HEq p q) (hs : HEq θ φ) :
    HEq (p.substitute θ) (q.substitute φ) := by
  subst G' D'
  cases eq_of_heq hp
  cases eq_of_heq hs
  rfl

/-- A written sequent is determined by its output context and the two retyped formula bodies. -/
private theorem law_heq {A : Signature.{u}} {G D : List A.SortType} (ctx : G = D)
    {p q : Formula A G} {p' q' : Formula A D} (h : HEq p p') (k : HEq q q') :
    (⟨G, p, q⟩ : Law A) = ⟨D, p', q'⟩ := by
  subst D
  rw [eq_of_heq h, eq_of_heq k]

/-- The two named inclusions give the same sequent on each independently declared endpoint Law. -/
private theorem law_square {A B C D : Signature.{u}} (l : SignatureNames A B) (r : SignatureNames A C)
    (n : SignatureNames B D) (m : SignatureNames C D) (eqn : composeNames l n = composeNames r m)
    (p : Law A) : n.law (l.law p) = m.law (r.law p) := by
  apply law_heq (list_square l.onSort r.onSort n.onSort m.onSort
    (fun s => congrArg (fun e : SignatureNames A D => e.onSort s) eqn) p.context)
  · exact formula_square l r n m eqn p.input
  · exact formula_square l r n m eqn p.conclusion

variable {P Q : PrimitivePresentation.{u}} {S : SharedSignature P.signature Q.signature}
    {u₀ : Interpretation P.theory Q.theory}

/-- The written comparison theory at the two selected endpoints of an admissible pair. -/
abbrev Pair.writtenTheory (U : Pair S u₀) (c : S.FixesSorts u₀.onSort) : Theory.{u} :=
  @SharedSignature.comparisonTheory (theory U.source) (theory U.target) U.shared U.representative (U.fixes_sorts c)

/-- The two destinations for a retained comparison name are the original theory and a larger selected pair. -/
private inductive Destination (U : Pair S u₀) where
  | original
  | larger (V : Pair S u₀) (source : U.source ≤ V.source) (target : U.target ≤ V.target)

namespace Destination

variable {U : Pair S u₀}

/-- The independent source theory at the destination. -/
private def src : Destination U → Theory.{u}
  | .original => P.theory
  | .larger V _ _ => theory V.source

/-- The independent target theory at the destination. -/
private def tgt : Destination U → Theory.{u}
  | .original => Q.theory
  | .larger V _ _ => theory V.target

/-- The actual representative supplied at the destination. -/
private def rep (d : Destination U) : Interpretation d.src d.tgt :=
  match d with
  | .original => u₀
  | .larger V _ _ => V.representative

/-- The shared vocabulary used by the destination comparison. -/
private def shared (d : Destination U) : SharedSignature d.src.signature d.tgt.signature :=
  match d with
  | .original => S
  | .larger V _ _ => V.shared

/-- The destination representative preserves the specified fixed sort names. -/
private theorem compatible (d : Destination U) (c : S.FixesSorts u₀.onSort) : d.shared.FixesSorts d.rep.onSort := by
  cases d with
  | original => exact c
  | larger V _ _ => exact V.fixes_sorts c

/-- The source vocabulary embeds by the designated context name map. -/
private def left (d : Destination U) : SignatureNames (signature U.source) d.src.signature :=
  match d with
  | .original => names U.source
  | .larger _ i _ => namesOfLE i

/-- The target vocabulary embeds by the independently designated context name map. -/
private def right (d : Destination U) : SignatureNames (signature U.target) d.tgt.signature :=
  match d with
  | .original => names U.target
  | .larger _ _ j => namesOfLE j

/-- The written comparison signature embeds by the maps defined on actual names. -/
private def namesMap (d : Destination U) : SignatureNames (U.shared.comparisonSignature U.representative.onSort)
    (d.shared.comparisonSignature d.rep.onSort) :=
  match d with
  | .original => U.ambient
  | .larger V i j => U.inclusion V i j

/-- Source primitives commute with the comparison vocabulary map. -/
private theorem source_square (d : Destination U) : composeNames (U.shared.sourceNames U.representative.onSort) d.namesMap =
    composeNames d.left (d.shared.sourceNames d.rep.onSort) := by cases d <;> rfl

/-- Target primitives commute with the comparison vocabulary map. -/
private theorem target_square (d : Destination U) : composeNames (U.shared.targetNames U.representative.onSort) d.namesMap =
    composeNames d.right (d.shared.targetNames d.rep.onSort) := by cases d <;> rfl

/-- The mapped source sort and its target value name agree with the destination translation. -/
private theorem sort_square (d : Destination U) (s : (signature U.source).SortType) :
    d.right.onSort (U.representative.onSort s) = d.rep.onSort (d.left.onSort s) := by cases d <;> rfl

/-- The source input contexts are named positionwise by the destination's left copy. -/
private theorem left_context (d : Destination U) {Γ : List (signature U.source).SortType} {Δ : List d.src.signature.SortType}
    (e : Γ.map d.left.onSort = Δ) :
    (Γ.map U.shared.leftSort).map d.namesMap.onSort = Δ.map d.shared.leftSort := by
  subst Δ
  apply list_square
  intro s
  cases d <;> rfl

/-- Translation and the target context inclusion commute on the original variable list. -/
private theorem translation_context (d : Destination U) {Γ : List (signature U.source).SortType}
    {Δ : List d.src.signature.SortType} (e : Γ.map d.left.onSort = Δ) :
    (Γ.map U.representative.onSort).map d.right.onSort = Δ.map d.rep.onSort := by
  subst Δ
  exact list_square _ _ _ _ d.sort_square _

/-- Naming a translated context in the comparison signature gives the destination target copy of the same variables. -/
private theorem right_context (d : Destination U) {Γ : List (signature U.source).SortType}
    {Δ : List d.src.signature.SortType} (e : Γ.map d.left.onSort = Δ) :
    ((Γ.map U.representative.onSort).map U.shared.rightSort).map d.namesMap.onSort =
      (Δ.map d.rep.onSort).map d.shared.rightSort := by
  refine (list_square U.shared.rightSort d.right.onSort d.namesMap.onSort d.shared.rightSort ?_ _).trans ?_
  · intro t
    cases d <;> rfl
  · exact congrArg (List.map d.shared.rightSort) (d.translation_context e)

/-- The output sort of a translated value is mapped to the designated result sort. -/
private theorem right_sort (d : Destination U) {s : (signature U.source).SortType} {t : d.src.signature.SortType}
    (e : d.left.onSort s = t) :
    d.namesMap.onSort (U.shared.rightSort (U.representative.onSort s)) = d.shared.rightSort (d.rep.onSort t) := by
  subst t
  cases d <;> rfl

/-- Each embedded operation has the actual target replacement of its retained source operation. -/
private theorem replacement (d : Destination U) (op : Operation (signature U.source)) :
    HEq (d.right.term (U.representative.translation.operation op)) (d.rep.translation.operation (d.left.operation op)) := by
  cases d with
  | original => exact U.ambient_operation op
  | larger V i j => exact U.inclusion_operation V i j op

/-- The relation replacement survives exactly as the written destination formula. -/
private theorem relation (d : Destination U) (r : (signature U.source).Rel) :
    HEq (d.right.formula (U.representative.translation.relation r)) (d.rep.translation.relation (d.left.onRel r)) := by
  cases d with
  | original => exact U.ambient_relation r
  | larger V i j => exact U.inclusion_relation V i j r

/-- The prescribed partial domain survives exactly as the written destination formula. -/
private theorem domain (d : Destination U) (p : (signature U.source).Partial) :
    HEq (d.right.formula (U.representative.translation.partialDomain p))
      (d.rep.translation.partialDomain (d.left.onPartial p)) := by
  cases d with
  | original => exact U.ambient_domain p
  | larger V i j => exact U.inclusion_domain V i j p

/-- The entire tuple of comparison symbols is preserved at a renamed primitive input profile. -/
private theorem substitutions (d : Destination U) (c : S.FixesSorts u₀.onSort)
    {Γ : List (signature U.source).SortType} {Δ : List d.src.signature.SortType} (e : Γ.map d.left.onSort = Δ) :
    HEq (d.namesMap.mapSub (U.shared.comparisonSubstitution U.representative.onSort (U.fixes_sorts c) Γ))
      (d.shared.comparisonSubstitution d.rep.onSort (d.compatible c) Δ) := by
  subst Δ
  cases d with
  | original => exact U.ambient_comparisonSubstitution c Γ
  | larger V i j => exact U.inclusion_comparisonSubstitution V i j c Γ

/-- Applying comparison at a transported sort respects the free context and the argument term. -/
private theorem apply_heq {A B : Signature.{u}} (sh : SharedSignature A B) (f : A.SortType → B.SortType)
    (c : sh.FixesSorts f) {Γ Δ : List (sh.comparisonSignature f).SortType} {s t : A.SortType}
    (ctx : Γ = Δ) (out : s = t) {p : Term _ Γ (sh.leftSort s)} {q : Term _ Δ (sh.leftSort t)}
    (h : HEq p q) : HEq (sh.applyComparison f c s p) (sh.applyComparison f c t q) := by
  subst Δ t
  cases eq_of_heq h
  rfl

/-- A retained output comparison acts on the same source term even across a primitive arity transport. -/
private theorem mapped_apply (d : Destination U) (c : S.FixesSorts u₀.onSort)
    {Γ : List U.shared.SortName} {Δ : List d.shared.SortName} {s : (signature U.source).SortType}
    {t : d.src.signature.SortType} (ctx : Γ.map d.namesMap.onSort = Δ) (out : d.left.onSort s = t)
    (p : Term (U.shared.comparisonSignature U.representative.onSort) Γ (U.shared.leftSort s))
    (q : Term (d.shared.comparisonSignature d.rep.onSort) Δ (d.shared.leftSort t)) (h : HEq (d.namesMap.term p) q) :
    HEq (d.namesMap.term (U.shared.applyComparison U.representative.onSort (U.fixes_sorts c) s p))
      (d.shared.applyComparison d.rep.onSort (d.compatible c) t q) := by
  cases d with
  | original =>
    exact (heq_of_eq (U.ambient_applyComparison c s p)).trans (apply_heq S u₀.onSort c ctx out h)
  | larger V i j =>
    exact (heq_of_eq (U.inclusion_applyComparison V i j c s p)).trans
      (apply_heq V.shared V.representative.onSort (V.fixes_sorts c) ctx out h)

/-- The named left side compares the very same primitive application on the retained variables. -/
private theorem comparison_left (d : Destination U) (c : S.FixesSorts u₀.onSort) (op : Operation (signature U.source)) :
    HEq (d.namesMap.term (U.shared.comparisonLeft U.representative (U.fixes_sorts c) op))
      (d.shared.comparisonLeft d.rep (d.compatible c) (d.left.operation op)) := by
  have inputs := congrArg Arity.inputs (d.left.operationArity op)
  have output := congrArg Arity.output (d.left.operationArity op)
  apply d.mapped_apply c (d.left_context inputs) output
  exact (term_square _ _ _ _ d.source_square (SharedSignature.primitiveTerm op)).trans
    (named_term_heq (d.shared.sourceNames d.rep.onSort) inputs output (names_primitiveTerm d.left op))

/-- The named right side substitutes the original retained comparison tuple into the original replacement term. -/
private theorem comparison_right (d : Destination U) (c : S.FixesSorts u₀.onSort) (op : Operation (signature U.source)) :
    HEq (d.namesMap.term (U.shared.comparisonRight U.representative (U.fixes_sorts c) op))
      (d.shared.comparisonRight d.rep (d.compatible c) (d.left.operation op)) := by
  let inputs := congrArg Arity.inputs (d.left.operationArity op)
  let output := congrArg Arity.output (d.left.operationArity op)
  unfold SharedSignature.comparisonRight
  rw [SignatureNames.term_substitute]
  apply subst_term_heq (d.right_context inputs) (d.left_context inputs) (d.right_sort output)
  · apply (term_square _ _ _ _ d.target_square (U.representative.translation.operation op)).trans
    exact named_term_heq (d.shared.targetNames d.rep.onSort) (d.translation_context inputs)
      ((d.sort_square _).trans (congrArg d.rep.onSort output)) (d.replacement op)
  · exact d.substitutions c inputs

/-- Renaming the translated positive formula commutes with substitution by the actual retained state symbols. -/
private theorem comparison_formula (d : Destination U) (c : S.FixesSorts u₀.onSort)
    {Γ : List (signature U.source).SortType} {Δ : List d.src.signature.SortType}
    (inputs : Γ.map d.left.onSort = Δ) (p : Formula (signature U.target) (Γ.map U.representative.onSort))
    (q : Formula d.tgt.signature (Δ.map d.rep.onSort)) (h : HEq (d.right.formula p) q) :
    HEq (d.namesMap.formula (((U.shared.targetNames U.representative.onSort).formula p).substitute
      (U.shared.comparisonSubstitution U.representative.onSort (U.fixes_sorts c) Γ)))
      (((d.shared.targetNames d.rep.onSort).formula q).substitute
        (d.shared.comparisonSubstitution d.rep.onSort (d.compatible c) Δ)) := by
  rw [SignatureNames.formula_substitute]
  apply subst_formula_heq (d.right_context inputs) (d.left_context inputs)
  · exact (formula_square _ _ _ _ d.target_square p).trans
      (named_formula_heq (d.shared.targetNames d.rep.onSort) (d.translation_context inputs) h)
  · exact d.substitutions c inputs

/-- Naming the two values in a partial or total equality retains the written value-graph test. -/
private theorem term_eq_heq {A : Signature.{u}} {Γ Δ : List A.SortType} {s t : A.SortType}
    (ctx : Γ = Δ) (out : s = t) {l r : Term A Γ s} {l' r' : Term A Δ t} (hl : HEq l l') (hr : HEq r r') :
    HEq (Formula.termEq l r) (Formula.termEq l' r') := by
  subst Δ t
  cases eq_of_heq hl
  cases eq_of_heq hr
  rfl

/-- Every guarded or unconditional primitive value equation keeps both sides of its value graph. -/
private theorem value_formula (d : Destination U) (c : S.FixesSorts u₀.onSort) (op : Operation (signature U.source)) :
    HEq (d.namesMap.formula (Formula.termEq (U.shared.comparisonLeft U.representative (U.fixes_sorts c) op)
      (U.shared.comparisonRight U.representative (U.fixes_sorts c) op)))
      (Formula.termEq (d.shared.comparisonLeft d.rep (d.compatible c) (d.left.operation op))
        (d.shared.comparisonRight d.rep (d.compatible c) (d.left.operation op))) := by
  rw [SignatureNames.formula_termEq]
  exact term_eq_heq (d.left_context (congrArg Arity.inputs (d.left.operationArity op)))
    (d.right_sort (congrArg Arity.output (d.left.operationArity op))) (d.comparison_left c op) (d.comparison_right c op)

/-- Truth at any two identified free contexts is the same formula. -/
private theorem truth_heq {A : Signature.{u}} {Γ Δ : List A.SortType} (ctx : Γ = Δ) :
    HEq (Formula.truth (sig := A) (Γ := Γ)) (Formula.truth (sig := A) (Γ := Δ)) := by cases ctx; rfl

/-- A total primitive or quantity retains its unconditional comparison Law. -/
private theorem unconditional (d : Destination U) (c : S.FixesSorts u₀.onSort) (op : Operation (signature U.source)) :
    d.namesMap.law (Law.equality (U.shared.comparisonLeft U.representative (U.fixes_sorts c) op)
      (U.shared.comparisonRight U.representative (U.fixes_sorts c) op)) =
      Law.equality (d.shared.comparisonLeft d.rep (d.compatible c) (d.left.operation op))
        (d.shared.comparisonRight d.rep (d.compatible c) (d.left.operation op)) := by
  let e := d.left_context (congrArg Arity.inputs (d.left.operationArity op))
  exact law_heq e (truth_heq e) (d.value_formula c op)

/-- The source relation atom keeps its independently named generator. -/
private theorem relation_input (d : Destination U) (r : (signature U.source).Rel) :
    HEq (d.namesMap.formula ((U.shared.sourceNames U.representative.onSort).formula (namedRelation r)))
      ((d.shared.sourceNames d.rep.onSort).formula (namedRelation (d.left.onRel r))) :=
  (formula_square _ _ _ _ d.source_square (namedRelation r)).trans
    (named_formula_heq _ (d.left.relInputs r) (names_namedRelation d.left r))

/-- The specified partial domain is retained as the guard in both of its written Laws. -/
private theorem domain_input (d : Destination U) (p : (signature U.source).Partial) :
    HEq (d.namesMap.formula ((U.shared.sourceNames U.representative.onSort).formula (namedDomain p)))
      ((d.shared.sourceNames d.rep.onSort).formula (namedDomain (d.left.onPartial p))) :=
  (formula_square _ _ _ _ d.source_square (namedDomain p)).trans
    (named_formula_heq _ (congrArg Arity.inputs (d.left.partialArity p)) (names_namedDomain d.left p))

/-- A retained observation still takes values in the shared fixed range. -/
private theorem observation_fixed (d : Destination U) (o : (signature U.source).Total)
    (fixed : ((signature U.source).totalArity o).output ∈ Set.range U.shared.left.onSort) :
    (d.src.signature.totalArity (d.left.onTotal o)).output ∈ Set.range d.shared.left.onSort := by
  rw [← show d.left.onSort ((signature U.source).totalArity o).output =
      (d.src.signature.totalArity (d.left.onTotal o)).output from congrArg Arity.output (d.left.totalArity o)]
  cases d with
  | original => exact (U.fixed_iff _).mp fixed
  | larger V i _ => exact (U.fixed_inclusion_iff V i _).mpr fixed

/-- Map all six primitive labels while retaining the observation tag and its fixed output sort. -/
private def primitiveLabel (d : Destination U) : SharedSignature.ComparisonLawName (P := theory U.source) (Q := theory U.target) U.shared → SharedSignature.ComparisonLawName (P := d.src) (Q := d.tgt) d.shared
  | .total t => .total (d.left.onTotal t)
  | .relation r => .relation (d.left.onRel r)
  | .domain p => .domain (d.left.onPartial p)
  | .partialValue p => .partialValue (d.left.onPartial p)
  | .quantity q => .quantity (d.left.onQuantity q)
  | .observation o h => .observation (d.left.onTotal o) (d.observation_fixed o h)

/-- Renaming a primitive preservation sequent gives its exact destination statement in each of the six cases. -/
private theorem primitive_law (d : Destination U) (c : S.FixesSorts u₀.onSort) (n : SharedSignature.ComparisonLawName (P := theory U.source) (Q := theory U.target) U.shared) :
    d.namesMap.law (U.shared.comparisonLaw U.representative (U.fixes_sorts c) n) =
      d.shared.comparisonLaw d.rep (d.compatible c) (d.primitiveLabel n) := by
  cases n with
  | total t => exact d.unconditional c (.total t)
  | quantity q => exact d.unconditional c (.quantity q)
  | observation o _ => exact d.unconditional c (.total o)
  | relation r =>
    let e := d.left.relInputs r
    exact law_heq (d.left_context e) (d.relation_input r)
      (d.comparison_formula c e _ _ (d.relation r))
  | domain p =>
    let e := congrArg Arity.inputs (d.left.partialArity p)
    exact law_heq (d.left_context e) (d.domain_input p)
      (d.comparison_formula c e _ _ (d.domain p))
  | partialValue p =>
    exact law_heq (d.left_context (congrArg Arity.inputs (d.left.partialArity p))) (d.domain_input p)
      (d.value_formula c (.partialOp p))

/-- The ambient identity name map reads the original context and both original formula bodies of a Law. -/
private theorem identity_law {A : Signature.{u}} (l : Law A) : (SignatureNames.identity A).law l = l := by
  apply law_heq (List.map_id l.context)
  · exact (formula_move_heq _ _).symm.trans (heq_of_eq (identityNames_formula l.input))
  · exact (formula_move_heq _ _).symm.trans (heq_of_eq (identityNames_formula l.conclusion))

/-- Reading the actual retained Law in the original theory recovers the statement of its required name. -/
private theorem original_law {A : PrimitivePresentation.{u}} (V : DeclarationContext A) (l : (theory V).LawName) :
    (names V).law ((theory V).law l) = A.theory.law (SelectedInterpretation.sourceLaw l) := by
  rw [theory_law]
  apply (names_selectLaw _ _).trans
  exact identity_law _

/-- A source Law keeps its own required name. -/
private def leftLabel (d : Destination U) (n : (theory U.source).LawName) : d.src.LawName :=
  match d with
  | .original => SelectedInterpretation.sourceLaw n
  | .larger _ i _ => requiredNameOfLE i n

/-- A target Law keeps its independently declared required name. -/
private def rightLabel (d : Destination U) (n : (theory U.target).LawName) : d.tgt.LawName :=
  match d with
  | .original => SelectedInterpretation.sourceLaw n
  | .larger _ _ j => requiredNameOfLE j n

/-- The source Law statement is the original one at this name inclusion. -/
private theorem source_law (d : Destination U) (n : (theory U.source).LawName) :
    d.left.law ((theory U.source).law n) = d.src.law (d.leftLabel n) := by
  cases d with
  | original => exact original_law _ _
  | larger _ i _ => exact namesOfLE_requiredLaw i n

/-- The target Law statement is the original one at this independent name inclusion. -/
private theorem target_law (d : Destination U) (n : (theory U.target).LawName) :
    d.right.law ((theory U.target).law n) = d.tgt.law (d.rightLabel n) := by
  cases d with
  | original => exact original_law _ _
  | larger _ _ j => exact namesOfLE_requiredLaw j n

/-- The comparison theory has the two families of independent required names and all six primitive equation labels. -/
private def lawLabel (d : Destination U) (c : S.FixesSorts u₀.onSort) :
    (U.writtenTheory c).LawName →
      (@SharedSignature.comparisonTheory d.src d.tgt d.shared d.rep (d.compatible c)).LawName
  | .inl n => .inl (d.leftLabel n)
  | .inr (.inl n) => .inr (.inl (d.rightLabel n))
  | .inr (.inr n) => .inr (.inr (d.primitiveLabel n))

/-- Every independent endpoint Law and every written preservation Law is renamed to its designated statement. -/
private theorem law_statement (d : Destination U) (c : S.FixesSorts u₀.onSort)
    (n : (U.writtenTheory c).LawName) :
    d.namesMap.law ((U.writtenTheory c).law n) =
      (@SharedSignature.comparisonTheory d.src d.tgt d.shared d.rep (d.compatible c)).law (d.lawLabel c n) := by
  rcases n with n | (n | n)
  · exact (law_square _ _ _ _ d.source_square ((theory U.source).law n)).trans
      (congrArg (d.shared.sourceNames d.rep.onSort).law (d.source_law n))
  · exact (law_square _ _ _ _ d.target_square ((theory U.target).law n)).trans
      (congrArg (d.shared.targetNames d.rep.onSort).law (d.target_law n))
  · exact d.primitive_law c n

end Destination

/-- The required Law at a selected endpoint names precisely its original ambient sequent. -/
theorem ambient_endpoint_law {A : PrimitivePresentation.{u}} (V : DeclarationContext A) (n : (theory V).LawName) :
    (names V).law ((theory V).law n) = A.theory.law (SelectedInterpretation.sourceLaw n) :=
  Destination.original_law V n

namespace Pair

variable (U V : Pair S u₀)

/-- The actual ambient Law name of either retained endpoint or of a retained primitive comparison. -/
def ambientLawName (c : S.FixesSorts u₀.onSort) :
    (U.writtenTheory c).LawName →
      (@SharedSignature.comparisonTheory P.theory Q.theory S u₀ c).LawName :=
  (Destination.original (U := U)).lawLabel c

/-- The actual Law name in a larger comparison presentation at the independently enlarged endpoints. -/
def inclusionLawName (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) (c : S.FixesSorts u₀.onSort) :
    (U.writtenTheory c).LawName →
      (V.writtenTheory c).LawName :=
  (Destination.larger V j₀ j₁).lawLabel c

/-- Embedding the selected comparison presentation reads its original endpoint and preservation sequents. -/
theorem ambient_law (c : S.FixesSorts u₀.onSort)
    (n : (U.writtenTheory c).LawName) :
    U.ambient.law ((U.writtenTheory c).law n) =
      (@SharedSignature.comparisonTheory P.theory Q.theory S u₀ c).law (U.ambientLawName c n) :=
  (Destination.original (U := U)).law_statement c n

/-- Every retained Law on the smaller comparison signature is the written Law at its included name. -/
theorem inclusion_law (j₀ : U.source ≤ V.source) (j₁ : U.target ≤ V.target) (c : S.FixesSorts u₀.onSort)
    (n : (U.writtenTheory c).LawName) :
    (U.inclusion V j₀ j₁).law ((U.writtenTheory c).law n) =
      (V.writtenTheory c).law (U.inclusionLawName V j₀ j₁ c n) :=
  (Destination.larger V j₀ j₁).law_statement c n

end Pair
end SHIGURE.SemanticChanges.ComparisonContext
end
