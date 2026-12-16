import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftAbsolute
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareExamples

/-!
# A conditional equation and unit after reduction

Both conditional charts evaluate a single coordinate which must be a unit.
A constant condition on that value can vanish after reduction without
vanishing on any lift.
-/

noncomputable section
namespace SHIGURE.ConditionalLift
open ConstrainedChanges SquareZero FamilyLift MvPolynomial

/-- Test the identity evaluation with a constant equation and a unit condition. -/
def test (c : ℤ) : PolynomialEvaluationChart ℤ :=
  PolynomialEvaluationChart.pullback (n := 1) (q := 1) (r := 0) (s := 1) (t := 1)
    Fin.elim0 (fun _ => X 0) (fun _ => C c) (fun _ => X 0)

/-- Evaluate the chart at one in any test algebra in which the equation holds. -/
def onePoint (S : Type) [CommRing S] (c : ℤ) (h : (c : S) = 0) : Total (test c) ℤ S := by
  let f := Algebra.ofId ℤ S
  have hc : f c = 0 := (f.commutes c).trans (by simpa using h)
  refine ⟨f, fun _ => 1, ?_⟩
  letI := f.toRingHom.toAlgebra
  unfold test
  rw [PolynomialEvaluationChart.pullback_pointCondition]
  refine ⟨fun j => Fin.elim0 j, fun _ => ?_, fun _ => ?_⟩
  · rw [aeval_C]
    exact hc
  · rw [aeval_X, aeval_X]
    exact isUnit_one

/-- No point of the larger ring can absorb the extra equation. -/
theorem noTwo (x : Total (test 2) ℤ (ZMod 4)) : False := by
  letI := x.1.toRingHom.toAlgebra
  have h := x.2.property
  unfold test at h
  rw [PolynomialEvaluationChart.pullback_pointCondition] at h
  have e := h.2.1 0
  simp only [map_ofNat] at e
  exact (by decide : (2 : ZMod 4) ≠ 0) e

/-- Both outcomes are detected by the absolute chart obstruction, without
supplying any lift as input to the obstructed case. -/
theorem contrast :
    let y := push (test 0) modTwo (onePoint (ZMod 4) 0 (by simp))
    let z := onePoint (ZMod 2) 2 (by decide)
    let hp : Function.Surjective modTwo := ZMod.castHom_surjective (by decide : 2 ∣ 4)
    obstruction modTwo (absolute (R := ℤ) (test 0)) y hp = 0 ∧
      obstruction modTwo (absolute (R := ℤ) (test 2)) z hp ≠ 0 := by
  intro y z hp
  have criterion (c : ℤ) (w : Total (test c) ℤ (ZMod 2)) :=
    zero_iff modTwo (absolute (test c)) (absolute (test c)) (push (test c) modTwo)
      (absolute_natural (test c) modTwo) w hp four_square
  refine ⟨(criterion 0 y).mpr ⟨⟨onePoint (ZMod 4) 0 (by simp), rfl⟩⟩, fun h => ?_⟩
  obtain ⟨x⟩ := (criterion 2 z).mp h
  exact noTwo x.val

end SHIGURE.ConditionalLift
