import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignObstruction

/-! # Inverse records for the two prescriptions on the integral diagram

For Theorem 8.6 the same state section gives the polynomial 3 − 2X
value one in every positively prescribed frame and five in the signed
frame on D(3). Reduction modulo five obstructs the latter inverse.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory MvPolynomial IndependentMarkedDiagram
open AtlasExample (charts)

local notation "positive" => twoSignDeclaration false
local notation "invariance" => twoSignInvariant false

variable {R : Type} [CommRing R] {q : Spec (.of R) ⟶ integral.left}
    {a b c : twoSignDiagram.OriginalAffineTest q}
    (ha : OriginalAffineTest.Allowed twoSignDiagram a positive)
    (hb : OriginalAffineTest.Allowed twoSignDiagram b positive)
    (hc : OriginalAffineTest.Allowed twoSignDiagram c positive)

/-- On every allowed test the recovered inverse of Definition 8.5
equals one, as follows from the equation for the actual readout. -/
theorem twoSign_atlasInverse :
    twoSignDiagram.atlasInverse positive invariance twoSign_admits ha () = 1 := by
  letI : Algebra ℤ R := (extraTestScalarMap (T := integral) q).toAlgebra
  let x := (OriginalAffineTest.readout twoSignDiagram a).coordinates
  have v := ha ordinaryStateCoordinate (Set.mem_singleton _)
  change x ordinaryStateCoordinate = (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    (q.appTop.hom 1) at v
  have val : aeval x (twoSignSpec.unitValue ()) = 1 := by
    change aeval x (C (3 : ℤ) - C (2 : ℤ) * X ordinaryStateCoordinate) = 1
    rw [map_sub, map_mul, MvPolynomial.aeval_X, v, map_one, map_one]
    norm_num
  have eq := (twoSignDiagram.atlasInverseRecord positive invariance twoSign_admits ha).inverse_mul ()
  rw [val, mul_one] at eq
  exact eq

/-- The actual atlas on D(2) and D(3) realizes the positive tests. -/
theorem twoSign_chart_atlasInverse (r : charts.I₀) :
    twoSignDiagram.atlasInverse positive invariance twoSign_admits (twoSignValid r).1 () = 1 :=
  twoSign_atlasInverse (twoSignValid r).1

/-- The two successive changes of frame in Theorem 8.6 still
give the inverse one for any three allowed frames on the test. -/
theorem twoSign_atlasInverse_triple :
    letI : Algebra ℤ R := (extraTestScalarMap (T := integral) q).toAlgebra
    (twoSignDiagram.transferAllowedExtraWitness positive invariance hb hc
      (twoSignDiagram.transferAllowedExtraWitness positive invariance ha hb
        (twoSignDiagram.atlasInverseRecord positive invariance twoSign_admits ha))).inverse () = 1 := by
  letI : Algebra ℤ R := (extraTestScalarMap (T := integral) q).toAlgebra
  rw [(twoSignDiagram.atlasInverseRecord_triple positive invariance twoSign_admits ha hb hc).1]
  exact twoSign_atlasInverse hc

/-- The opposite prescription admits an allowed signed test on D(3)
where even existence of an inverse record would make five a unit. -/
theorem twoSign_no_inverse_records :
    ¬ ∀ (S : Type) [CommRing S] (p : Spec (.of S) ⟶ integral.left)
      (t : twoSignDiagram.OriginalAffineTest p),
      OriginalAffineTest.Allowed twoSignDiagram t (twoSignDeclaration true) →
        Nonempty (OriginalAffineTest.ExtraWitness twoSignDiagram t) := by
  intro records
  obtain ⟨w⟩ := records OrdinaryThreeRing ordinaryThreeMap _ twoSignAllowedNegative
  have five : IsUnit (5 : OrdinaryThreeRing) := by
    letI : Algebra ℤ OrdinaryThreeRing := (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra
    exact (twoSignTest_iff true _ twoSignAllowedNegative).mp w.conditions
  let residue : OrdinaryThreeRing →+* ZMod 5 :=
    IsLocalization.Away.lift (g := Int.castRingHom (ZMod 5)) (x := 3)
      (by
        change IsUnit (3 : ZMod 5)
        exact ⟨⟨3, 2, by decide, by decide⟩, rfl⟩)
  have zero : residue (5 : OrdinaryThreeRing) = 0 := by
    rw [map_ofNat]
    decide
  letI : Fact (1 < 5) := ⟨by decide⟩
  exact (show ¬ IsUnit (0 : ZMod 5) from not_isUnit_zero) (zero ▸ five.map residue)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
