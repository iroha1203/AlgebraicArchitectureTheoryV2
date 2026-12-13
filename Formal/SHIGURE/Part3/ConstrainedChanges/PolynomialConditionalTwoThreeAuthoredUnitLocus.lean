import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAuthoredRectangularAffineLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeAuthoredProbeCoordinates
import Mathlib.Data.ZMod.Basic

/-! # A common authored unit condition on the two original signed members -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Use the section ring of each original localization as the coefficient ring for the unit
condition of Corollary 8.9. -/
private abbrev memberSections (i : Fin 2) := Γ(localCover.X i, ⊤)

/-- Identify each localized state line with a free rank-one module to impose the unit test in the
chart of Corollary 8.9. -/
private def memberFrame (i : Fin 2) :
    Marked.freeModuleSheaf (localCover.X i) 1 ≅ (localUnframed i).str.carrier SortName.state :=
  Marked.Examples.twoThreeRankOneFreeIso (localCover.X i) ≪≫ (unitModulePullbackIso (localCover.f i)).symm

/-- Test the sole evaluated coordinate itself for invertibility in the affine presentation of
Corollary 8.9. -/
private abbrev memberUnitCondition (i : Fin 2) (_ : Fin 1) :
    MvPolynomial (Fin 1) (memberSections i) :=
  MvPolynomial.X (0 : Fin 1)

/-- Use the rank-one frames with one unit test and no extra equations to recover the allowed points
of Corollary 8.9. -/
private def allowedMemberPoints (i : Fin 2) :=
  authoredRectangularAffineRingPointEquiv (memberFrame i) (memberFrame i)
    (fun _ : Unit => twoThreeOriginalMemberStateProbe i) (fun _ : Unit => twoThreeOriginalMemberStateProbe i)
    (Int.castRingHom (memberSections i)) (fun _ : Fin 1 => twoThreeEndpointProbePolynomial)
    (fun j : Fin 0 => Fin.elim0 j) (memberUnitCondition i)

/-- Identify sections on D(2) with the ring inverting two to verify the positive unit test for
Equation (8.1). -/
private abbrev coefficientTwo : memberSections 0 ≃+* Localization.Away (2 : ℤ) :=
  (Scheme.ΓSpecIso (.of (Localization.Away (2 : ℤ)))).commRingCatIsoToRingEquiv

/-- Identify sections on D(3) with the ring inverting three to test the signed value modulo two in
Equation (8.1). -/
private abbrev coefficientThree : memberSections 1 ≃+* Localization.Away (3 : ℤ) :=
  (Scheme.ΓSpecIso (.of (Localization.Away (3 : ℤ)))).commRingCatIsoToRingEquiv

/-- Since three maps to one modulo two, extend reduction to D(3) to detect failure of the unit test
in Equation (8.1). -/
private def residueAtTwo : Localization.Away (3 : ℤ) →+* ZMod 2 :=
  IsLocalization.Away.lift (g := Int.castRingHom (ZMod 2)) (x := 3) (by
    rw [show Int.castRingHom (ZMod 2) (3 : ℤ) = 1 by decide]
    exact isUnit_one)

/-- Transport invertibility of two from its localization to the actual section value on D(2) for
Equation (8.1). -/
private theorem memberTwoValueUnit : IsUnit (twoThreeOriginalMemberProbeValue 0) := by
  rw [twoThreeOriginalMemberProbe_values.1]
  have two : IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) 2) :=
    IsLocalization.Away.algebraMap_isUnit 2
  let f : ℤ →+* memberSections 0 :=
    coefficientTwo.symm.toRingHom.comp (algebraMap ℤ (Localization.Away (2 : ℤ)))
  have mapped : IsUnit (f 2) := two.map coefficientTwo.symm.toRingHom
  have scalar : f (2 : ℤ) = (1 : memberSections 0) + 1 := calc
    f 2 = f (1 + 1) := rfl
    _ = f 1 + f 1 := map_add f 1 1
    _ = _ := by simp only [map_one]
  exact scalar ▸ mapped

/-- Reduction modulo two kills the signed value on D(3), excluding it from the unit locus in
Equation (8.1). -/
private theorem memberThreeValueNotUnit : ¬ IsUnit (twoThreeOriginalMemberProbeValue 1) := by
  rw [twoThreeOriginalMemberProbe_values.2]
  intro unit
  let f := residueAtTwo.comp coefficientThree.toRingHom
  have mapped : IsUnit ((-1 : ZMod 2) + -1) := by
    simpa only [map_add, map_neg, map_one] using unit.map f
  rw [show (-1 : ZMod 2) + -1 = 0 by decide] at mapped
  exact not_isUnit_zero mapped

/-- The same signed original probe value is a unit over D(2) and a nonunit over D(3). -/
theorem twoThreeOriginalMemberProbe_unit :
    IsUnit (twoThreeOriginalMemberProbeValue 0) ∧ ¬ IsUnit (twoThreeOriginalMemberProbeValue 1) :=
  ⟨memberTwoValueUnit, memberThreeValueNotUnit⟩

/-- The authored unit condition has a coordinate-ring point reading the actual
D(2) identification. It has no point reading the actual D(3) identification. -/
theorem twoThreeAuthoredUnitLocus_members :
    (∃ x, ((allowedMemberPoints 0) x).val = (originalFixedEndpoint 0).onSort SortName.state) ∧
      ¬ ∃ x, ((allowedMemberPoints 1) x).val = (originalFixedEndpoint 1).onSort SortName.state := by
  constructor
  · let a := (originalFixedEndpoint 0).onSort SortName.state
    have h : IsUnit (twoThreeOriginalMemberProbeValue 0) := twoThreeOriginalMemberProbe_unit.1
    let y : {α : (localUnframed 0).str.carrier SortName.state ≅
        (localUnframed 0).str.carrier SortName.state //
      (fun _ : Fin 1 => endpointPolynomialProbeValue α
        (fun _ : Unit => twoThreeOriginalMemberStateProbe 0)
        (fun _ : Unit => twoThreeOriginalMemberStateProbe 0)
        (Int.castRingHom (memberSections 0)) twoThreeEndpointProbePolynomial) ∈
        SHIGURE.ConstrainedChanges.PolynomialEvaluationChart.valueLocus
          (fun j : Fin 0 => Fin.elim0 j) (memberUnitCondition 0) (memberSections 0)} :=
      ⟨a, ⟨fun j => Fin.elim0 j, fun _ => by
        rw [memberUnitCondition, MvPolynomial.aeval_X]
        exact h⟩⟩
    exact ⟨(allowedMemberPoints 0).symm y,
      congrArg Subtype.val ((allowedMemberPoints 0).apply_symm_apply y)⟩
  · rintro ⟨x, hx⟩
    have h := ((allowedMemberPoints 1) x).property.2 0
    rw [memberUnitCondition, MvPolynomial.aeval_X, hx] at h
    exact twoThreeOriginalMemberProbe_unit.2 h

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
