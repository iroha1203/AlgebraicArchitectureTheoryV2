import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentGeneratorPins

/-! # The actual same-endpoint identity record fails original arrow admission -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open CategoryTheory SemanticChanges PolynomialCandidateIndexedExecution

attribute [local instance] chartNativeGroupoid

/-- An arrow isomorphism transports invertibility under the pin functor, ruling out identity
admission in the Construction 8.8 example. -/
private theorem mapArrowIso_isIso {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) {a b : Arrow C} (e : a ≅ b) (invertible : IsIso (F.map a.hom)) : IsIso (F.map b.hom) := by
  letI := invertible
  let u := F.mapIso (Arrow.leftFunc.mapIso e)
  let v := F.mapIso (Arrow.rightFunc.mapIso e)
  have square : u.hom ≫ F.map b.hom = F.map a.hom ≫ v.hom := by
    change F.map e.hom.left ≫ F.map b.hom = F.map a.hom ≫ F.map e.hom.right
    have commute : e.hom.left ≫ b.hom = a.hom ≫ e.hom.right := e.hom.w
    exact (F.map_comp e.hom.left b.hom).symm.trans
      ((congrArg (fun h => F.map h) commute).trans (F.map_comp a.hom e.hom.right))
  have paste : F.map b.hom = u.inv ≫ F.map a.hom ≫ v.hom := by
    rw [← square, Iso.inv_hom_id_assoc]
  rw [paste]
  infer_instance

/-- The lawful alternative on D(2) has the same original endpoint
identification but fails admission. An isomorphism of the whole changes
would make the actual collapse's native pin action invertible. -/
theorem chartIdentityEndpoint_rejected : ¬ chartGate 0 (chartIdentityEndpoint 0).fst := by
  rintro ⟨comparison⟩
  have a : (chartEdge 0).obj (chartIdentityObject 0) =
      SemanticChanges.change _ (chartIdentityArrow 0) :=
    chartEdge_originalGenerator 0 (chartIdentityRecord 0) (chartIdentityRecord_law 0)
  have b : (chartEdge 0).obj (chartOriginalRecord 0) =
      SemanticChanges.change _ (chartCollapseArrow 0) :=
    chartEdge_originalGenerator 0 (chartRecord 0) (chartRecord_law 0)
  have whole : SemanticChanges.change _ (chartIdentityArrow 0) ≅
      SemanticChanges.change _ (chartCollapseArrow 0) :=
    (eqToIso a).symm ≪≫ comparison ≪≫ eqToIso b
  have identityInvertible : IsIso ((chartPinFunctor 0).map (chartIdentityArrow 0)) := by
    rw [chartIdentityArrow_pin 0]
    infer_instance
  have invertible : IsIso ((chartPinFunctor 0).map (chartCollapseArrow 0)) :=
    mapArrowIso_isIso (chartPinFunctor 0) whole.hom.iso identityInvertible
  exact chartCollapseArrow_pin_not_injective
    ((CategoryTheory.isIso_iff_bijective _).mp invertible).1

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
