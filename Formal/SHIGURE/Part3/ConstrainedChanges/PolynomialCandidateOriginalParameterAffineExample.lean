import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineExtraConditions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # The nonzero retained quadratic parameter on the actual D(6) test -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory SchemeDescent MvPolynomial PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples ActualModelExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

/-- Use the D(2) member of the integral cover to read the Theorem 8.6 parameter on D(6). -/
private abbrev two : localCover.I₀ := (0 : Fin 2)
/-- Take global sections of D(6) as the ring for testing the two Definition 8.5 coordinate
conditions. -/
private abbrev R : Type := Γ(overlapScheme, ⊤)
/-- Fix the quadratic pairwise datum whose descended parameter is tested under Theorem 8.6. -/
private abbrev D := originalPairwise

/-- Use the map from D(6) to D(2) to interpret the integer coefficients of the Definition 8.5 tests.
-/
local instance : Algebra ℤ R :=
  SHIGURE.globalSectionsAlgebra (affineTestOver (T := integralTest) (cover := localCover) two overlapToTwo)

/-- Recover the chart candidate by base change to read its retained coordinate as one in Theorem
8.6. -/
private theorem quadraticMemberParameter_one (r : localCover.I₀) :
    (D.chartNativeData r).parameters () (0 : Fin 1) = 1 := by
  letI : Algebra ℤ Γ(localCover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest integralTest localCover r)
  change (quadraticSpec.chartPointCandidateEquiv (originalCoverPoint r)).data.parameters () (0 : Fin 1) = 1
  rw [originalCoverPoint_candidate r]
  change algebraMap ℤ Γ(localCover.X r, ⊤)
    ((quadraticSpec.chartPointCandidateEquiv quadraticChartPoint).data.parameters () (0 : Fin 1)) = 1
  rw [chartPoint_recovers_candidate]
  change algebraMap ℤ Γ(localCover.X r, ⊤) 1 = 1
  exact map_one _

/-- The global retained parameter reads as one in the actual C2 frame
on the original map from D(6) to D(2). -/
theorem originalQuadraticAffineParameter_one :
    (D.affineTestRawData two overlapToTwo).parameters () (0 : Fin 1) = 1 :=
  (D.affineTestParameter_recovers two overlapToTwo () (0 : Fin 1)).trans
    ((congrArg (fun x => overlapToTwo.appTop.hom x) (quadraticMemberParameter_one two)).trans (map_one _))

/-- Negate only the state frame to test the Definition 8.5 conditions on the rank-one quadratic
example. -/
private noncomputable def stateSign : quadraticSpec.ComparisonMatrices R :=
  fun _ s => match s with
    | .state => -1
    | .parameter | .value => 1

/-- Compute the single matrix entry acting on the state-valued parameter in the Definition 8.5 chart
test. -/
private theorem stateSign_parameter (x : quadraticSpec.RawData R) :
    (x.changeChart stateSign).parameters () (0 : Fin 1) = -x.parameters () (0 : Fin 1) := by
  let G : PolynomialBasisFamily R (fun _ : ActualModelExamples.signature.SortType => 1) := stateSign ()
  change G.natural.app R SortName.state (x.parameters ()) (0 : Fin 1) = _
  have read := PolynomialBasisFamily.natural_app (sig := ActualModelExamples.signature)
    G R SortName.state (x.parameters ()) (0 : Fin 1)
  let A : Matrix (Fin 1) (Fin 1) R := (G SortName.state).val
  have entry : A 0 0 = -1 := by
    change ((-1 : Matrix.GeneralLinearGroup (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) 0 0 = -1
    simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq]
  change _ = ∑ j : Fin 1, algebraMap R R (A 0 j) * x.parameters () j at read
  simpa only [Fin.sum_univ_one, Algebra.algebraMap_self, RingHom.id_apply, entry, neg_one_mul] using read

/-- Apply the sign change to the descended D(6) coordinates before checking Definition 8.5
admissibility. -/
private abbrev signedRaw : quadraticSpec.RawData R :=
  (D.affineTestRawData two overlapToTwo).changeChart stateSign

/-- Use recovery of the original value one to obtain the signed input for both Definition 8.5
polynomials. -/
private theorem signedParameter :
    signedRaw.parameters () (0 : Fin 1) = -1 :=
  (stateSign_parameter (D.affineTestRawData two overlapToTwo)).trans
    (congrArg Neg.neg originalQuadraticAffineParameter_one)

/-- Locate the sole retained entry among the quadratic coordinates used in both Definition 8.5
polynomials. -/
private abbrev parameterCoordinate : quadraticSpec.Coordinate := .inr (.inr ⟨(), (0 : Fin 1)⟩)

/-- Reduce the Definition 8.5 extra equation on any raw quadratic datum to its retained entry minus
one. -/
private theorem extra_read (x : quadraticSpec.RawData R) :
    MvPolynomial.aeval x.coordinates (quadraticSpec.extraEquation ()) =
      x.parameters () (0 : Fin 1) - 1 := by
  have polynomial : quadraticSpec.extraEquation () =
      (MvPolynomial.X parameterCoordinate : MvPolynomial quadraticSpec.Coordinate ℤ) -
        (1 : MvPolynomial quadraticSpec.Coordinate ℤ) := rfl
  rw [polynomial, map_sub, MvPolynomial.aeval_X, map_one]; rfl

/-- Identify the Definition 8.5 unit polynomial with the retained entry to check invertibility after
negation. -/
private theorem unit_read (x : quadraticSpec.RawData R) :
    MvPolynomial.aeval x.coordinates (quadraticSpec.unitValue ()) =
      x.parameters () (0 : Fin 1) :=
  MvPolynomial.aeval_X x.coordinates parameterCoordinate

/-- Map D(6) sections to the rationals to detect the nonzero Definition 8.5 residual after the sign
change. -/
private noncomputable abbrev testRational : R →+* ℚ :=
  overlapToRational.comp (Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom

/-- The actual chart value and its computed inverse are both one on the
original descended data. -/
theorem originalQuadraticAffineUnit_one :
    MvPolynomial.aeval (D.affineTestRawData two overlapToTwo).coordinates (quadraticSpec.unitValue ()) = 1 ∧
      D.affineTestUnitInverse two overlapToTwo () = 1 := by
  have value := (unit_read (D.affineTestRawData two overlapToTwo)).trans originalQuadraticAffineParameter_one
  have h := (D.affineTest_value_isUnit two overlapToTwo ()).val_inv_mul
  change D.affineTestUnitInverse two overlapToTwo () * _ = 1 at h
  rw [value, mul_one] at h
  exact ⟨value, h⟩

/-- Negating the actual state frame changes the retained value to minus
one. It remains a unit with inverse minus one, while the original extra
equation rejects the changed raw chart on this same affine test. -/
theorem originalQuadraticAffineSign_rejected :
    MvPolynomial.aeval signedRaw.coordinates (quadraticSpec.extraEquation ()) ≠ 0 ∧
      MvPolynomial.aeval signedRaw.coordinates (quadraticSpec.unitValue ()) = -1 ∧
      IsUnit (MvPolynomial.aeval signedRaw.coordinates (quadraticSpec.unitValue ())) ∧
      (-1 : R) * MvPolynomial.aeval signedRaw.coordinates (quadraticSpec.unitValue ()) = 1 := by
  have value := (unit_read signedRaw).trans signedParameter
  refine ⟨?_, value, value.symm ▸ (isUnit_one : IsUnit (1 : R)).neg, ?_⟩
  · rw [extra_read, signedParameter]
    intro h
    have mapped : (-1 : ℚ) - 1 = 0 := by
      have evaluated : testRational ((-1 : R) - 1) = testRational 0 := congrArg testRational h
      simpa only [map_sub, map_neg, map_one, map_zero] using evaluated
    exact (by norm_num : (-1 : ℚ) - 1 ≠ 0) mapped
  · rw [value]
    simp

/-- The signed coordinates cannot define a candidate of the same
quadratic chart on the original test. -/
theorem originalQuadraticAffineSign_not_candidate :
    ¬ ∃ c : CandidateDiagram quadraticSpec R, c.data = signedRaw := by
  rintro ⟨c, same⟩
  exact originalQuadraticAffineSign_rejected.1 (same ▸ c.equations ())

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
