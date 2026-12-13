import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticPulledCoefficients
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignObstruction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafExample

/-! # Arithmetic Laws on the admitted integral diagram of Definition 8.5

## Implementation notes

Use the actual frames of `twoSign_admits` on D(2) and D(3). Varying a scalar
in the state Law keeps both fixed names, the shared parameter frame, the
quadratic model and the prescribed state column unchanged. An unmarked
example would not test the interaction with the prescribed sections.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry PolynomialRealizations IndependentMarkedDiagram
open AtlasExample (charts)

/-- Attach the state Law x + x = n • x to the original vertex of Definition 8.5. -/
def stateLaws (n : ℤ) : DiagramLaws twoSignSpec where
  Name _ := Unit
  finite _ := inferInstance
  law _ _ := ⟨[.state], .state, ArithmeticSheafExample.law n⟩

/-- In each frame the rank-one state coordinates obey doubling on every test algebra. -/
private theorem doubling_coefficients {R : Type} [CommRing R] [Algebra ℤ R]
    (x : twoSignSpec.RawData R) : (stateLaws 2).Coefficients x := by
  refine ((stateLaws 2).coefficients_iff x).mpr fun v =>
    ((stateLaws 2).generators_iff x v).mpr ?_
  intro i S _ _ t
  funext j
  change t .here j + t .here j = algebraMap R S (algebraMap ℤ R 2) * t .here j
  rw [map_ofNat, map_ofNat, two_mul]

/-- The assignment with state coordinate one detects the failed Law in any
nonzero chart ring of this rank-one example. -/
private theorem unit_fails {R : Type} [CommRing R] [Algebra ℤ R] [Nontrivial R]
    (x : twoSignSpec.RawData R) : ¬ (stateLaws 1).Coefficients x := by
  intro h
  have test := ((stateLaws 1).generators_iff x ()).mp
    (((stateLaws 1).coefficients_iff x).mp h ()) ()
  have e := congrFun (test R ⟨fun _ _ => 1⟩) (0 : Fin 1)
  change (1 : R) + 1 = algebraMap R R (algebraMap ℤ R 1) * 1 at e
  rw [map_one, map_one, one_mul] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

/-- Definition 8.5. Both actual charts pass the doubling test. The same
admitted frame on D(3) fails the test with scalar one. -/
theorem stateLaws_pulled :
    (∀ r, (stateLaws 2).PulledHolds twoSignDiagram (charts.f r)) ∧
    ¬ (stateLaws 1).PulledHolds twoSignDiagram ordinaryThreeMap := by
  constructor
  · intro r
    exact ((stateLaws 2).coefficients_iff_pulled twoSignDiagram (twoSignCharts r)).mp
      (@doubling_coefficients (charts.X r) _
        (extraTestScalarMap (T := integral) (charts.f r)).toAlgebra _)
  · let f : OrdinaryThreeRing →+* ℚ :=
      IsLocalization.Away.lift (g := Int.castRingHom ℚ) (x := 3)
        (by change IsUnit (3 : ℚ); norm_num)
    letI : Nontrivial OrdinaryThreeRing :=
      ⟨0, 1, fun h => (zero_ne_one : (0 : ℚ) ≠ 1)
        ((map_zero f).symm.trans ((congrArg f h).trans (map_one f)))⟩
    let a : twoSignDiagram.OriginalAffineTest ordinaryThreeMap := twoSignCharts (1 : Fin 2)
    intro h
    exact @unit_fails OrdinaryThreeRing _ (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra _
      (OriginalAffineTest.readout twoSignDiagram a)
      (((stateLaws 1).coefficients_iff_pulled twoSignDiagram a).mpr h)

/-- Theorem 8.6. The local calculation distinguishes the two Laws on the
same independent marked diagram over Spec ℤ. -/
theorem stateLaws_sheaf :
    (stateLaws 2).SheafHolds twoSignDiagram ∧ ¬ (stateLaws 1).SheafHolds twoSignDiagram :=
  ⟨((stateLaws 2).sheafHolds_iff_atlas twoSignDiagram charts).mpr stateLaws_pulled.1,
    fun h => stateLaws_pulled.2
      ((stateLaws 1).pulledHolds_of_sheafHolds twoSignDiagram ordinaryThreeMap h)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
