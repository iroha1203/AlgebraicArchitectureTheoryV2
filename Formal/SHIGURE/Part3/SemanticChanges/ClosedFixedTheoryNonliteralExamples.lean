import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryBasicExamples
import Formal.SHIGURE.Part1.TranslationComparison

/-! # A strict-let representative of a closed-fixed theory arrow

The fixed zero is replaced by `let z := zero; z`, while the independent ambient
one may still change. Existing positive proof trees identify the replacement
with the named term. The actual Theory quotient, its under triangle, and the
generic fixed-model pullback therefore accept this nonliteral representative.

## Implementation notes

The comparison uses equality substitution and existential rules for arbitrary
terms, including partial terms. A literal replacement condition would reject
this representative; the existing quotient equivalence supplies the triangle.
No additional semantic comparison premise is used.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.ClosedFixedTheoryNonliteralExamples

open CategoryTheory

/-- API for the example: strict binding followed by its bound variable has the
original value graph, using only existing rules and no definedness premise. -/
def letVarGraphAt {T : Theory.{u}} {Γ Δ : List T.signature.SortType}
    {s : T.signature.SortType} (t : Term T.signature Γ s)
    (ρ : Renaming Γ Δ) (y : Var Δ s) :
    Derivation T ((Term.letBind t (.var .here)).graphAt ρ y) (t.graphAt ρ y) ×
    Derivation T (t.graphAt ρ y) ((Term.letBind t (.var .here)).graphAt ρ y) := by
  let p := t.graphAt ρ y
  let body : Formula T.signature (s :: Δ) :=
    (t.graphAt (fun i => .there (ρ i)) .here).conj
      (.atom (.eq .here (.there y)))
  let template : Formula T.signature (s :: s :: Δ) :=
    t.graphAt (fun i => .there (.there (ρ i))) .here
  have atHead : template.rename (Renaming.openHead .here) =
      t.graphAt (fun i => .there (ρ i)) .here := by
    dsimp only [template]
    rw [Term.graphAt_rename]
    rfl
  have atOut : template.rename (Renaming.openHead (.there y)) =
      p.rename (fun i => .there i) := by
    dsimp only [template, p]
    rw [Term.graphAt_rename, Term.graphAt_rename]
    rfl
  have eliminate : Derivation T body (p.rename (fun i => .there i)) := by
    have d := Derivation.eqSubst (T := T) template
      (Var.here : Var (s :: Δ) s) (.there y)
    rw [atHead, atOut] at d
    exact .cut (.andIntro (.andRight _ _) (.andLeft _ _)) d
  have filled : body.rename (Renaming.openHead y) =
      p.conj (.atom (.eq y y)) := by
    simp only [body, Formula.rename_conj, Term.graphAt_rename,
      Formula.rename_atom, Atomic.rename_eq]
    rfl
  have introduce : Derivation T p body.ex := by
    have d := Derivation.existsIntro (T := T) body y
    rw [filled] at d
    exact .cut (.andIntro (.refl _) (.cut (.truth _) (.eqRefl y))) d
  change Derivation T body.ex p × Derivation T p body.ex
  exact ⟨Derivation.existsElimPlain eliminate, introduce⟩

/-- The canonical operation graphs inherit both actual strict-let proof trees. -/
def letVarGraph {T : Theory.{u}} {Γ : List T.signature.SortType}
    {s : T.signature.SortType} (t : Term T.signature Γ s) :
    Derivation T (Term.letBind t (.var .here)).graph t.graph ×
    Derivation T t.graph (Term.letBind t (.var .here)).graph :=
  letVarGraphAt t (fun i => .there i) .here

/-- Replace only fixed zero by a strict let; ambient one retains its named term. -/
def modifiedTranslation (b : Bool) :
    Translation NameOnlyBasicExamples.ambientSignature
      NameOnlyBasicExamples.ambientSignature id where
  operation
    | .total false =>
        .letBind ((ClosedFixedTheoryBasicExamples.ambientNames b).toTranslation.operation
          (.total false)) (.var .here)
    | .total true =>
        (ClosedFixedTheoryBasicExamples.ambientNames b).toTranslation.operation (.total true)
    | .partialOp p => PEmpty.elim p
    | .quantity q => PEmpty.elim q
  relation := fun r => PEmpty.elim r
  partialDomain := fun p => PEmpty.elim p

/-- The actual fixed primitive's replacement differs as syntax by its outer constructor. -/
theorem fixed_zero_not_literal (b : Bool) :
    (modifiedTranslation b).operation (.total false) ≠
      (ClosedFixedTheoryBasicExamples.ambientNames b).toTranslation.operation (.total false) := by
  intro h
  change Term.letBind _ _ = Term.app _ _ at h
  cases h

/-- The real interpretation obtains totality from the named proof and the
backward graph proof; all three empty primitive families and Laws are discharged. -/
def modifiedInterpretation (b : Bool) :
    Interpretation NameOnlyBasicExamples.ambientSignature.emptyTheory
      NameOnlyBasicExamples.ambientSignature.emptyTheory where
  onSort := id
  translation := modifiedTranslation b
  total
    | false => .cut (((ClosedFixedTheoryBasicExamples.ambientNames b).toInterpretation
        (T := NameOnlyBasicExamples.ambientSignature.emptyTheory)).total false)
        ((letVarGraph (T := NameOnlyBasicExamples.ambientSignature.emptyTheory)
          ((ClosedFixedTheoryBasicExamples.ambientNames b).toTranslation.operation
          (.total false))).2.existsMono)
    | true => ((ClosedFixedTheoryBasicExamples.ambientNames b).toInterpretation
        (T := NameOnlyBasicExamples.ambientSignature.emptyTheory)).total true
  quantity := fun q => PEmpty.elim q
  partialDefined := fun p => PEmpty.elim p
  definedPartial := fun p => PEmpty.elim p
  preserves := fun law => PEmpty.elim law

/-- All operation, relation, and partial-domain comparison families are proved
in the original ambient theory by the existing derivation system. -/
theorem translation_equivalent (b : Bool) :
    Translation.Equivalent
      (S := NameOnlyBasicExamples.ambientSignature.emptyTheory)
      (T := NameOnlyBasicExamples.ambientSignature.emptyTheory)
      (modifiedTranslation b) (ClosedFixedTheoryBasicExamples.ambientNames b).toTranslation := by
  apply Translation.Equivalent.of_primitives
  · intro op
    cases op with
    | total f =>
      cases f with
      | false =>
        exact Derivation.Equivalent.of_derivations
          (letVarGraph (T := NameOnlyBasicExamples.ambientSignature.emptyTheory)
            ((ClosedFixedTheoryBasicExamples.ambientNames b).toTranslation.operation
              (.total false))).1
          (letVarGraph (T := NameOnlyBasicExamples.ambientSignature.emptyTheory)
            ((ClosedFixedTheoryBasicExamples.ambientNames b).toTranslation.operation
              (.total false))).2
      | true => exact .refl _
    | partialOp p => exact PEmpty.elim p
    | quantity q => exact PEmpty.elim q
  · intro r; exact PEmpty.elim r
  · intro p; exact PEmpty.elim p

/-- Definition 1.9 equivalence follows from the full primitive proof-tree comparison. -/
theorem interpretation_equivalent (b : Bool) :
    (modifiedInterpretation b).Equivalent
      ((ClosedFixedTheoryBasicExamples.ambientNames b).toInterpretation
        (T := NameOnlyBasicExamples.ambientSignature.emptyTheory)) := by
  exact Interpretation.Equivalent.of_translation
    (l := modifiedInterpretation b)
    (r := (ClosedFixedTheoryBasicExamples.ambientNames b).toInterpretation
      (T := NameOnlyBasicExamples.ambientSignature.emptyTheory))
    rfl (translation_equivalent b)

/-- The original Theory quotient identifies the strict-let and named representatives. -/
theorem quotient_eq_named (b : Bool) :
    Theory.ofInterpretation (modifiedInterpretation b) =
      (ClosedFixedTheoryBasicExamples.ambientNames b).theoryHom :=
  (Theory.ofInterpretation_eq_iff _ _).2 (interpretation_equivalent b)

/-- The closed fixed vocabulary commutes via quotient equality of the representatives. -/
theorem modified_triangle (b : Bool) :
    ClosedFixedTheoryBasicExamples.fixedNames.val.ambientHom ≫
      Theory.ofInterpretation (modifiedInterpretation b) =
        ClosedFixedTheoryBasicExamples.fixedNames.val.ambientHom := by
  rw [quotient_eq_named]
  exact ClosedFixedTheoryBasicExamples.good_triangle b

/-- The actual closed-fixed category admits the nonliteral interpretation class. -/
def modified (b : Bool) : ClosedFixedTheory.Hom
    ClosedFixedTheoryBasicExamples.fixedTheory ClosedFixedTheoryBasicExamples.fixedTheory :=
  ClosedFixedTheory.Hom.mk (Theory.ofInterpretation (modifiedInterpretation b))
    (modified_triangle b)

/-- Equality in the closed-fixed category uses its actual quotient-arrow extensionality. -/
theorem modified_eq_good (b : Bool) : modified b = ClosedFixedTheoryBasicExamples.good b := by
  apply ClosedFixedTheory.Hom.ext
  exact quotient_eq_named b

/-- The same equality holds for the underlying mathlib under-category morphisms. -/
theorem modified_under_eq_good (b : Bool) :
    (modified b).hom = (ClosedFixedTheoryBasicExamples.good b).hom := by
  rw [modified_eq_good]

/-- Every original fixed model and arrow has the same generic pullback for both representatives. -/
theorem pullback_eq_named (D : Structure NameOnlyBasicExamples.fixedSignature) (b : Bool) :
    ClosedFixedTheory.pullback D (modified b) =
      ClosedFixedTheory.pullback D (ClosedFixedTheoryBasicExamples.good b) := by
  rw [modified_eq_good]

/-- On the independent original model, the nonliteral arrow produces the actual changed model. -/
theorem pullback_original :
    (ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData (modified false)).obj
      ClosedFixedTheoryBasicExamples.originalModel = ClosedFixedTheoryBasicExamples.changedModel := by
  rw [pullback_eq_named]
  rfl

/-- On the actual changed model as well, the nonliteral representative has exactly
its named counterpart's generic fixed-model pullback. -/
theorem pullback_changed :
    (ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData (modified false)).obj
      ClosedFixedTheoryBasicExamples.changedModel =
    (ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData
      (ClosedFixedTheoryBasicExamples.good false)).obj ClosedFixedTheoryBasicExamples.changedModel := by
  rw [pullback_eq_named]

/-- The independent zero and one readout after the original-model pullback is false. -/
theorem pullback_original_total (b : Bool) :
    ((ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData (modified false)).obj
      ClosedFixedTheoryBasicExamples.originalModel).model.obj.total b Assignment.empty = false := by
  have ht : HEq
      ((ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData (modified false)).obj
        ClosedFixedTheoryBasicExamples.originalModel).model.obj.total
      ClosedFixedTheoryBasicExamples.changedModel.model.obj.total := by
    rw [pullback_original]
  rw [eq_of_heq ht]
  exact ClosedFixedTheoryBasicExamples.changedModel_total b

/-- The generic pullback generates the full prescribed reduct on the actual changed model. -/
theorem pullback_changed_fixed :
    ClosedFixedTheoryBasicExamples.fixedNames.val.restrict
      ((ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData (modified false)).obj
        ClosedFixedTheoryBasicExamples.changedModel).model.obj = NameOnlyBasicExamples.fixedData :=
  ClosedFixedTheory.pullback_obj_reduct NameOnlyBasicExamples.fixedData (modified false)
    ClosedFixedTheoryBasicExamples.changedModel

end SHIGURE.SemanticChanges.ClosedFixedTheoryNonliteralExamples
