import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgePath

/-! # Read the original marked unary value in the retained source model -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory TensorRealization

/-- The selected partial is exactly the original unary partial. -/
def selectedPartial : context.partials := ⟨(), Set.mem_univ _⟩

/-- A matching list of renamed input sorts preserves the pure tensor of ones used to evaluate the
marked partial in Construction 7.5. -/
private theorem transport_ones {S : Signature.{0}} (f : S.SortType → theory.signature.SortType)
    (Γ : List S.SortType) (Δ : List theory.signature.SortType) (h : Γ.map f = Δ) :
    domainInputs (S := S) (readModel fourScalars).obj.toTensorStructure f Γ Δ h
        (PiTensorProduct.tprod fourScalars (fun _ => (1 : fourScalars))) =
      PiTensorProduct.tprod fourScalars (fun _ => (1 : fourScalars)) := by
  subst Δ
  change renamedArgumentsEquiv (S := S) (readModel fourScalars).obj.toTensorStructure f Γ
    (PiTensorProduct.tprod fourScalars _) = _
  refine (renamedArgumentsEquiv_tprod (S := S) (readModel fourScalars).obj.toTensorStructure f Γ
    (fun _ => (1 : fourScalars))).trans ?_
  apply congrArg (PiTensorProduct.tprod fourScalars)
  funext j
  obtain ⟨i, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  exact renameArguments_apply_mapEquiv (S := S) (readModel fourScalars).obj.toTensorStructure f Γ _ i

/-- The middle source vertex retains the marked pure input in its actual unary domain. -/
def retainedMark : sourceModel.val.obj.dom selectedPartial :=
  ⟨PiTensorProduct.tprod fourScalars (fun _ => (1 : fourScalars)), by
    let i := context.inclusion.substitution.mapScalars (algebraMap ℤ fourScalars)
    change domainInputs (S := context.selected.signature) (readModel fourScalars).obj.toTensorStructure
      i.onSort _ _ (i.partialInputs selectedPartial)
      (PiTensorProduct.tprod fourScalars (fun _ => (1 : fourScalars))) ∈
        (readModel fourScalars).obj.dom (i.partialOp selectedPartial)
    exact Submodule.mem_top⟩

/-- The value of the marked partial at the original retained vertex is one. -/
theorem retainedMark_read :
    sourceModel.val.obj.partialValue selectedPartial retainedMark = (1 : fourScalars) := by
  let i := context.inclusion.substitution.mapScalars (algebraMap ℤ fourScalars)
  change (singleArgumentEquiv (readModel fourScalars).obj.carrier (some true))
    (domainInputs (S := context.selected.signature) (readModel fourScalars).obj.toTensorStructure i.onSort
      _ _ (i.partialInputs selectedPartial) (PiTensorProduct.tprod fourScalars (fun _ => (1 : fourScalars)))) =
    (1 : fourScalars)
  rw [transport_ones]
  exact markedInput_read fourScalars

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
