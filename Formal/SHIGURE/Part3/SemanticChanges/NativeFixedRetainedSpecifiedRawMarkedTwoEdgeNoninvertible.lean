import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgePath
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorFixedObservationModels
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! # Neither original marked edge is invertible in the actual fixed total -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory Opposite TensorRealization

/-- Recover invertibility in the fiber from a vertical total isomorphism to rule it out for the two
marked edges of Theorem 7.7. -/
private theorem vertical_reflectsIso {I : Type*} [Category* I]
    (F : Iᵒᵖ ⥤ Cat) (i : I) {X Y : F.obj (op i)} (f : X ⟶ Y)
    (h : IsIso (NativeFixedReduct.verticalArrow F i f)) : IsIso f := by
  let V := NativeFixedReduct.verticalArrow F i f
  letI : IsIso V := h
  let e := asIso V
  have fiberIso : IsIso V.fiber := by
    change IsIso e.hom.fiber
    exact (TotalEndpointIso.ofIso_stateIso_hom e) ▸
      (inferInstance : IsIso (TotalEndpointIso.ofIso e).stateIso.hom)
  letI : IsIso V.fiber := fiberIso
  let unitor := (F.toPseudoFunctor'.mapId (.mk (op i))).hom.toNatTrans.app Y
  have same : V.fiber ≫ unitor = f := by
    change (f ≫ (F.toPseudoFunctor'.mapId (.mk (op i))).inv.toNatTrans.app Y) ≫ unitor = _
    rw [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
    exact @Category.comp_id (F.obj (op i)) _ X Y f
  exact same ▸ (inferInstance : IsIso (V.fiber ≫ unitor))

/-- An actual total inverse would invert the original zero map on the collapsed carrier. -/
theorem sourceEdge_noninvertible (a : fourScalars) : ¬ IsIso (sourceEdge a) := by
  intro h
  let rows := FixedRetained.rows chosen contexts sharedNames (@kept) (@sharedTrees)
    (@keptRelations) (@keptPartials) fourScalars sourceData
  letI : IsIso (sourceState a) := vertical_reflectsIso rows index (sourceState a) h
  let forget : FixedRetained.Models chosen contexts sharedNames fourScalars sourceData index ⥤
      Specified.Models context.selected fourScalars := Functor.Fiber.fiberInclusion
  let carrier := forget ⋙ (modelProperty context.selected fourScalars).ι ⋙
    NativeTensorObservation.diagramCarrierAt (some false)
  exact sourceState_collapses a ((ModuleCat.mono_iff_injective (carrier.map (sourceState a))).mp inferInstance)

/-- Both adjacent edges remain the same independent noninvertible original states. -/
theorem originalChain_noninvertible :
    (¬ IsIso (changeNerveEdge originalChain 0 1 (by decide))) ∧
      (¬ IsIso (changeNerveEdge originalChain 1 2 (by decide))) :=
  ⟨originalChain_adjacent.1.symm ▸ sourceEdge_noninvertible 3,
    originalChain_adjacent.2.symm ▸ sourceEdge_noninvertible 5⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
