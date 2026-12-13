import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeChain

/-! # Noninvertibility of both original edges in the native Tensor total -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- Multiplication by zero identifies the integers zero and one on the first free carrier, testing
noninvertibility in Theorem 7.7. -/
private theorem zero_carrier_not_injective (a : ℤ) :
    ¬ Function.Injective ((fixedMap scalars 0 a).val.hom.onSort (some false)) := by
  intro injective
  have zero (x : ℤ) : (fixedMap scalars 0 a).val.hom.onSort (some false) x = 0 := by
    change (0 : ℤ) • x = 0
    exact zero_smul _ _
  exact Int.zero_ne_one (injective ((zero 0).trans (zero 1).symm))

/-- A total isomorphism supplies a left inverse on the first free carrier, giving an injectivity
test for the chain in Theorem 7.7. -/
private theorem nativeState_injective {X Y : OriginalTotal scalars} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (f.fiber.hom.onSort (some false)) := by
  let e := asIso f
  change Function.Injective (e.hom.fiber.hom.onSort (some false))
  rw [← TotalEndpointIso.ofIso_stateIso_hom e]
  let k := (TotalEndpointIso.ofIso e).stateIso
  refine Function.LeftInverse.injective (g := k.inv.hom.onSort (some false)) ?_
  intro x
  exact congrArg (fun g => g.hom.onSort (some false) x) k.hom_inv_id

/-- Use the sole discrete theory index to express the two integral changes of Theorem 7.7 as
vertical arrows. -/
private abbrev fixtureIndex : Index.{0} := Discrete.mk PUnit.unit

/-- For Theorem 7.7, a vertical state collapsing the first free sort remains noninjective after the
identity comparison. -/
private theorem noIso_of_vertical_collapse (a : ℤ) (f : object ⟶ object)
    (state : f.val = NativeFixedReduct.verticalArrow (mixedModels theories scalars)
      fixtureIndex (fixedMap scalars 0 a).val) : ¬ IsIso f.val := by
  intro h
  letI := h
  apply zero_carrier_not_injective a
  intro x y same
  apply nativeState_injective f.val
  rw [state]
  exact congrArg
    (fun z : ℤ => (((mixedModels theories scalars).toPseudoFunctor'.mapId
      (.mk (Opposite.op fixtureIndex))).inv.toNatTrans.app
      (fixedObject scalars).val).hom.onSort (some false) z) same

/-- Include the integral fixed fiber in the ambient category to test invertibility of the two
changes in Theorem 7.7. -/
private noncomputable abbrev inclusion : TwoEdgeFixedTotal ⥤ OriginalTotal scalars :=
  Functor.Fiber.fiberInclusion

/-- Apply the vertical collapse test to the first integral edge with second scalar three in Theorem
7.7. -/
private theorem firstAmbient_noninvertible : ¬ IsIso (inclusion.map positive.{0}) :=
  noIso_of_vertical_collapse 3 positive.{0} positive_original.{0}

/-- Apply the vertical collapse test to the second integral edge with second scalar five in Theorem
7.7. -/
private theorem secondAmbient_noninvertible : ¬ IsIso (inclusion.map secondEdge) :=
  noIso_of_vertical_collapse 5 secondEdge rfl

/-- Since inclusion preserves isomorphisms, ambient noninvertibility excludes a fixed inverse for
the edge in Theorem 7.7. -/
private theorem notIso_inclusion {X Y : TwoEdgeFixedTotal} (f : X ⟶ Y)
    (h : ¬ IsIso (inclusion.map f)) : ¬ IsIso f := by
  intro invertible
  letI := invertible
  exact h (inferInstanceAs (IsIso (inclusion.map f)))

/-- The two original edges are noninvertible in the fixed fiber. -/
theorem originalEdges_noninvertible : (¬ IsIso positive.{0}) ∧ (¬ IsIso secondEdge) :=
  ⟨notIso_inclusion positive.{0} firstAmbient_noninvertible,
    notIso_inclusion secondEdge secondAmbient_noninvertible⟩

/-- Given a specified edge with noninvertible image, transfer that obstruction to the mapped simplex
in Theorem 7.7. -/
private theorem notIso_mappedEdge {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X : ChangeNerveGroupoid C 2) (i j : Fin 3) (h : i ≤ j)
    {f : X.of.obj i ⟶ X.of.obj j} (edge : changeNerveEdge X i j h = f)
    (noninvertible : ¬ IsIso (F.map f)) :
    ¬ IsIso (changeNerveEdge ((changeNerveMap F 2).obj X) i j h) := by
  rw [changeNerveMap_edge, edge]
  exact noninvertible

/-- Both adjacent arrows of the original whole chain are noninvertible
in the ambient native Tensor total category. -/
theorem originalWholeChain_adjacent_noninvertible :
    (¬ IsIso (changeNerveEdge originalWholeChain 0 1 (by decide))) ∧
      (¬ IsIso (changeNerveEdge originalWholeChain 1 2 (by decide))) :=
  ⟨notIso_mappedEdge inclusion originalChain 0 1 (by decide)
      originalChain_adjacent.1 firstAmbient_noninvertible,
    notIso_mappedEdge inclusion originalChain 1 2 (by decide)
      originalChain_adjacent.2 secondAmbient_noninvertible⟩

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
