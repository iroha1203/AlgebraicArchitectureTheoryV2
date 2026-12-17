import Formal.SHIGURE.Part4.DeformationsObstructions.ChartShiftedZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedTest

/-! # Vanishing and nonvanishing of the actual cotangent obstruction in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver Core.Constants SquareZero
namespace Test.ShiftedChart


attribute [local instance] PointChart.loops PointChart.faces PointChart.free PointChart.finite

/-- The specified Ext class of the original operations with a fixed comparison. -/
def obstructionAt {a : (signs.extend (ZMod 4)).C2 (compareWith forward)}
    (src : signs.Source modTwo (compareWith forward) a) :=
  let v := src.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
  let x := (src.constants loose).point v
  letI := x.toRingHom.toAlgebra
  letI := (modTwo.comp x).toRingHom.toAlgebra
  let f := Chart.based modTwo x
  FamilyLift.obstruction f ((universal signs (compareWith forward) loose).represent (ZMod 2)
    (universal_valid _ _ _)) (Comparison.original f src (src.fixed_value loose v))
    (ZMod.castHom_surjective (by decide : 2 ∣ 4))

/-- Without the extra comparison the original family gives a lift. -/
theorem unobstructed : obstructionAt unchanged = 0 := by
  have z := unchanged.fixed_detected loose (ZMod.castHom_surjective (by decide : 2 ∣ 4))
    square (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
  exact z.1.mpr (z.2.mpr ⟨⟨unchanged.lift,fun _ _ => rfl,fun _ _ => zero_add _⟩⟩)

/-- For the same two loops, translating the comparison by two leaves a
nonzero specified Ext class detected in H¹ of the deformation complex. -/
theorem obstructed : obstructionAt doubled ≠ 0 := by
  have z := doubled.fixed_detected loose (ZMod.castHom_surjective (by decide : 2 ∣ 4))
    square (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
  exact fun h => shifted_nonzero (z.1.mp h)

end Test.ShiftedChart

end SHIGURE.AffineReduction
