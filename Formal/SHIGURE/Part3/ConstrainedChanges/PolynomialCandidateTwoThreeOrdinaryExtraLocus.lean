import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOrdinaryExtraFrames
import Mathlib.Data.ZMod.Basic

/-! # The D(3) extra locus with a prescribed ordinary coordinate

## Implementation notes

For Definition 8.5 impose the global section one on the retained column.
We test the actual unit in the localization. Passing to a field of fractions
would make both nonzero values invertible and erase the distinction.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates IndependentMarkedDiagram

/-- Include the actual retained state coordinate with prescribed value one
in the original fixed declarations. -/
def ordinaryStatePrescription : OriginalExtraCoordinates ordinaryUnitSpec integral where
  labels := {ordinaryStateCoordinate}
  value _ := 1

/-- Evaluate the extra polynomial before testing invertibility. -/
private theorem ordinary_value (negative : Bool) :
    letI : Algebra ℤ OrdinaryThreeRing := (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra
    aeval (OriginalAffineTest.readout originalOrdinaryUnitDiagram (originalOrdinaryUnitTest negative)).coordinates
      (ordinaryUnitSpec.unitValue ()) = if negative then 5 else 3 := by
  letI : Algebra ℤ OrdinaryThreeRing := (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra
  let coordinate := (OriginalAffineTest.readout originalOrdinaryUnitDiagram (originalOrdinaryUnitTest negative)).coordinates
  change aeval coordinate (C (4 : ℤ) - X ordinaryStateCoordinate) = _
  have constant : aeval coordinate (C (4 : ℤ) : MvPolynomial ordinaryUnitSpec.Coordinate ℤ) = 4 := by
    simp only [map_ofNat]
  have variableValue := (MvPolynomial.aeval_X (R := ℤ) coordinate ordinaryStateCoordinate).trans
    (originalOrdinaryUnitTest_coordinate negative)
  calc
    _ = aeval coordinate (C (4 : ℤ)) - aeval coordinate (X ordinaryStateCoordinate) := map_sub _ _ _
    _ = 4 - (if negative then -1 else 1) := congrArg₂ (fun a b : OrdinaryThreeRing => a - b) constant variableValue
    _ = _ := by cases negative <;> norm_num

/-- The unmodified frame realizes the prescribed global section. -/
private theorem ordinary_positive_allowed :
    OriginalAffineTest.Allowed originalOrdinaryUnitDiagram (originalOrdinaryUnitTest false) ordinaryStatePrescription := by
  intro i hi
  have same : i = ordinaryStateCoordinate := Set.mem_singleton_iff.mp hi
  subst i
  change (OriginalAffineTest.readout originalOrdinaryUnitDiagram (originalOrdinaryUnitTest false)).coordinates
    ordinaryStateCoordinate = (Scheme.ΓSpecIso (.of OrdinaryThreeRing)).commRingCatIsoToRingEquiv
      (ordinaryThreeMap.appTop.hom 1)
  rw [originalOrdinaryUnitTest_coordinate, map_one, map_one]
  rfl

/-- Unit check for Definition 8.5. At the prescribed coordinate one the polynomial 4 minus X
evaluates to three, which the chart localization inverts. -/
private theorem ordinary_three_isUnit : IsUnit (3 : OrdinaryThreeRing) := by
  have h : IsUnit (algebraMap ℤ OrdinaryThreeRing (3 : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit 3
  simpa only [map_ofNat] using h

/-- The prescribed frame is allowed and the original semantic unit
polynomial in that frame evaluates to 3, a unit on D(3). -/
theorem ordinaryUnit_allowed_positive :
    originalOrdinaryUnitDiagram.HasOriginalExtrasOn ordinaryStatePrescription (originalOrdinaryUnitTest false) := by
  refine ⟨ordinary_positive_allowed, ?_⟩
  letI : Algebra ℤ OrdinaryThreeRing := (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra
  constructor
  · intro i
    nomatch i
  · intro i
    cases i
    change IsUnit (aeval (OriginalAffineTest.readout originalOrdinaryUnitDiagram
      (originalOrdinaryUnitTest false)).coordinates (ordinaryUnitSpec.unitValue ()))
    rw [ordinary_value]
    exact ordinary_three_isUnit

/-- Reduction modulo five extends over D(3) since three maps to a unit. -/
private def ordinaryResidueFive : OrdinaryThreeRing →+* ZMod 5 :=
  IsLocalization.Away.lift (g := Int.castRingHom (ZMod 5)) (x := 3)
    (by
      change IsUnit (3 : ZMod 5)
      exact ⟨⟨3, 2, by decide, by decide⟩, rfl⟩)

/-- The other actual frame of the same original diagram gives 5 in the
semantic unit condition. Reduction modulo 5 disproves its invertibility. -/
theorem ordinaryUnit_other_frame_rejected :
    ¬ OriginalAffineTest.ExtraConditions originalOrdinaryUnitDiagram (originalOrdinaryUnitTest true) := by
  intro h
  letI : Algebra ℤ OrdinaryThreeRing := (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra
  have unit := h.unit ()
  change IsUnit (aeval (OriginalAffineTest.readout originalOrdinaryUnitDiagram
    (originalOrdinaryUnitTest true)).coordinates (ordinaryUnitSpec.unitValue ())) at unit
  rw [ordinary_value] at unit
  have zero : ordinaryResidueFive (5 : OrdinaryThreeRing) = 0 := by
    rw [map_ofNat]
    decide
  change IsUnit (5 : OrdinaryThreeRing) at unit
  letI : Fact (1 < 5) := ⟨by decide⟩
  exact (show ¬ IsUnit (0 : ZMod 5) from not_isUnit_zero) (zero ▸ unit.map ordinaryResidueFive)

/-- The signed state frame also changes the prescribed original coordinate
itself, so it cannot serve as an allowed presentation with value one. -/
theorem ordinaryUnit_other_frame_changes_fixed_coordinate :
    ¬ OriginalAffineTest.Allowed originalOrdinaryUnitDiagram (originalOrdinaryUnitTest true) ordinaryStatePrescription := by
  intro h
  have differs := h ordinaryStateCoordinate (Set.mem_singleton _)
  change (OriginalAffineTest.readout originalOrdinaryUnitDiagram (originalOrdinaryUnitTest true)).coordinates
    ordinaryStateCoordinate = (Scheme.ΓSpecIso (.of OrdinaryThreeRing)).commRingCatIsoToRingEquiv
      (ordinaryThreeMap.appTop.hom 1) at differs
  rw [originalOrdinaryUnitTest_coordinate, map_one, map_one] at differs
  change (-1 : OrdinaryThreeRing) = 1 at differs
  have bad := congrArg ordinaryResidueFive differs
  rw [map_neg, map_one] at bad
  exact (show (-1 : ZMod 5) ≠ 1 by decide) bad

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
