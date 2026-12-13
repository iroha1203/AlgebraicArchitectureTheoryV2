import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedSpecifiedTensorMergedObservationModels

/-! # The original specified partial operation at a nonzero retained target input -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample

open CategoryTheory TensorRealization

/-- Given matching input lists under renaming, transport the pure tensor of ones to test the
retained partial value in Construction 7.5. -/
private theorem transport_ones {S : Signature.{0}} (f : S.SortType → targetTheory.signature.SortType)
    (Γ : List S.SortType) (Δ : List targetTheory.signature.SortType) (h : Γ.map f = Δ) :
    domainInputs (S := S) targetModel.obj.toTensorStructure f Γ Δ h
        (PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ))) =
      PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)) := by
  subst Δ
  change renamedArgumentsEquiv (S := S) targetModel.obj.toTensorStructure f Γ
    (PiTensorProduct.tprod ℚ _) = _
  refine (renamedArgumentsEquiv_tprod (S := S) targetModel.obj.toTensorStructure f Γ
    (fun _ => (1 : ℚ))).trans ?_
  apply congrArg (PiTensorProduct.tprod ℚ)
  funext j
  obtain ⟨i, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  exact renameArguments_apply_mapEquiv (S := S) targetModel.obj.toTensorStructure f Γ _ i

/-- The actual retained target partial operation sends its pure unary input 1 to 1. -/
theorem merged_retained_target_partial_at_one :
    let p : Retained.V.partials := ⟨(), Set.mem_univ _⟩
    let x : InputTensor ℚ Retained.target.obj.carrier (Retained.V.selected.partialArity p).inputs :=
      PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ))
    Retained.target.obj.partialValue p ⟨x, by trivial⟩ = (1 : ℚ) := by
  let p : Retained.V.partials := ⟨(), Set.mem_univ _⟩
  let i := Retained.V.inclusion.substitution.mapScalars (algebraMap ℚ ℚ)
  change (PiTensorProduct.lift (targetModel.obj.total true))
    (domainInputs (S := Retained.V.selected.signature) targetModel.obj.toTensorStructure i.onSort
      _ _ (i.partialInputs p) (PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)))) = (1 : ℚ)
  rw [transport_ones]
  exact (PiTensorProduct.lift.tprod (φ := targetModel.obj.total true) (fun _ => (1 : ℚ))).trans (by rfl)

end SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample
