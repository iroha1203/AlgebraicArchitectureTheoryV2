import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Independent fixed constants and changing ambient primitives

The source names one nullary constant. The ambient structure has independent
zero and one values on Bool, so sort preservation alone cannot fix the reduct.
-/

namespace SHIGURE.NameOnlyBasicExamples

/-- One sort with one fixed nullary primitive. -/
def fixedSignature : Signature.{0} where
  SortType := Unit
  Total := Unit
  totalArity _ := ⟨[], ()⟩
  Rel := PEmpty
  relInputs := fun x => PEmpty.elim x
  Partial := PEmpty
  partialArity := fun x => PEmpty.elim x
  Quantity := PEmpty
  quantityArity := fun x => PEmpty.elim x

/-- The same sort with two independent nullary primitives. -/
def ambientSignature : Signature.{0} where
  SortType := Unit
  Total := Bool
  totalArity _ := ⟨[], ()⟩
  Rel := PEmpty
  relInputs := fun x => PEmpty.elim x
  Partial := PEmpty
  partialArity := fun x => PEmpty.elim x
  Quantity := PEmpty
  quantityArity := fun x => PEmpty.elim x

/-- Select either actual ambient primitive without changing the sort. -/
def names (b : Bool) : SignatureNames fixedSignature ambientSignature where
  onSort := id
  onTotal _ := b
  onRel := fun x => PEmpty.elim x
  onPartial := fun x => PEmpty.elim x
  onQuantity := fun x => PEmpty.elim x
  totalArity _ := rfl
  relInputs := fun x => PEmpty.elim x
  partialArity := fun x => PEmpty.elim x
  quantityArity := fun x => PEmpty.elim x

/-- Independent ambient values: zero is false and one is true. -/
def ambientStructure : Structure ambientSignature where
  carrier _ := Bool
  total b _ := b
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The independent original ambient model. -/
def ambientModel : Model ambientSignature.emptyTheory := ambientStructure.emptyModel

/-- The independently prescribed fixed datum has zero equal to false. -/
def fixedData : Structure fixedSignature where
  carrier _ := Bool
  total _ _ := false
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The positive name map pulls the whole actual model back to the original datum. -/
theorem positive_pullback :
    (((names false).toInterpretation (T := ambientSignature.emptyTheory)).pullback.obj ambientModel).obj =
      fixedData := by
  rw [SignatureNames.toInterpretation_pullback_obj_restrict]
  refine Structure.ext rfl (heq_of_eq rfl) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext r; exact PEmpty.elim r
  · funext p; exact PEmpty.elim p
  · exact Function.hfunext (by rfl) (fun p _ _ => PEmpty.elim p)
  · funext q; exact PEmpty.elim q

/-- Selecting one instead of zero changes the actual fixed primitive value. -/
theorem negative_reduct : (names true).restrict ambientStructure ≠ fixedData := by
  intro h
  have hh := congrArg (fun A : Structure fixedSignature =>
    (⟨A.carrier, A.total () Assignment.empty⟩ : Σ X : Unit → Type, X ())) h
  have value : (true : Bool) = false := eq_of_heq (Sigma.mk.inj hh).2
  exact Bool.noConfusion value

/-- The same sort map can fail the actual full fixed-reduct condition. -/
theorem negative_pullback :
    (((names true).toInterpretation (T := ambientSignature.emptyTheory)).pullback.obj ambientModel).obj ≠
      fixedData := by
  rw [SignatureNames.toInterpretation_pullback_obj_restrict]
  exact negative_reduct

end SHIGURE.NameOnlyBasicExamples
