import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeData

/-! # Noninvertibility of both original tensor edges -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

private theorem notInjectiveZeroCarrier (a : ℤ) :
    ¬ Function.Injective ((fixedMap scalars 0 a).val.hom.onSort (some false)) := by
  intro injective
  have zero (x : ℤ) : (fixedMap scalars 0 a).val.hom.onSort (some false) x = 0 := by
    change (0 : ℤ) • x = 0
    exact zero_smul _ _
  exact Int.zero_ne_one (injective ((zero 0).trans (zero 1).symm))

private theorem nativeState_injective {X Y : TwoEdgeFixedTotal} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (f.val.fiber.hom.onSort (some false)) := by
  let e := Functor.Fiber.fiberInclusion.mapIso (asIso f)
  change Function.Injective (e.hom.fiber.hom.onSort (some false))
  rw [← TotalEndpointIso.ofIso_stateIso_hom e]
  let k := (TotalEndpointIso.ofIso e).stateIso
  refine Function.LeftInverse.injective (g := k.inv.hom.onSort (some false)) ?_
  intro x
  exact congrArg (fun g => g.hom.onSort (some false) x) k.hom_inv_id

private abbrev fixtureIndex : Index.{0} := Discrete.mk PUnit.unit

private theorem noIso_of_vertical_collapse (a : ℤ) (f : object ⟶ object)
    (state : f.val = NativeFixedReduct.verticalArrow (mixedModels theories scalars)
      fixtureIndex (fixedMap scalars 0 a).val) : ¬ IsIso f := by
  intro h
  letI := h
  apply notInjectiveZeroCarrier a
  intro x y same
  apply nativeState_injective f
  rw [state]
  exact congrArg
    (fun z : ℤ => (((mixedModels theories scalars).toPseudoFunctor'.mapId
      (.mk (Opposite.op fixtureIndex))).inv.toNatTrans.app
      (fixedObject scalars).val).hom.onSort (some false) z) same

/-- Each total edge still collapses an original variable carrier. -/
theorem originalEdges_noninvertible : (¬ IsIso positive.{0}) ∧ (¬ IsIso secondEdge) :=
  ⟨noIso_of_vertical_collapse 3 positive.{0} positive_original.{0},
    noIso_of_vertical_collapse 5 secondEdge rfl⟩

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
