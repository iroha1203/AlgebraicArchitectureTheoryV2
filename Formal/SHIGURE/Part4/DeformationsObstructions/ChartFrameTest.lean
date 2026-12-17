import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFrame
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapTest

/-!
# The framed torsor of Section 12.4 on two loops modulo four

The same reduction and layout allow a nonzero translation of framed
lifts for the identity comparison and no lift for the doubled comparison.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open Ariadne Quiver
namespace Test
open SquareZero
namespace FrameChart

attribute [local instance] PointChart.loops PointChart.faces PointChart.free PointChart.finite

/-- Positive example for Section 12.4. The relative derivation between
the two lifts of the identity comparison moves the actual loop maps. -/
theorem moves :
    let v := unchanged.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
    let hp : Function.Surjective modTwo := ZMod.castHom_surjective (by decide : 2 ∣ 4)
    let T := unchanged.fixedTorsor loose v hp square ⟨initial⟩
    let d := T.vsub modified initial
    d ≠ 0 ∧ T.vadd d initial = modified := by
  intro v hp T d
  have e : T.vadd d initial = modified := T.vsub_vadd' modified initial
  refine ⟨?_,e⟩
  intro z
  have eqn : modified = initial := e.symm.trans
    ((congrArg (fun t => T.vadd t initial) z).trans (T.zero_vadd initial))
  exact distinct_components (congrArg Difference.component eqn)

/-- Negative example for Section 12.4. The obstructed point fiber
rules out a torsor on the actual lifts for every additive group. -/
theorem no_torsor (G : Type*) [AddGroup G] :
    IsEmpty (AddTorsor G (doubled.Actual loose Set.univ)) := by
  let v := doubled.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
  refine ⟨fun T => ?_⟩
  obtain ⟨g⟩ := T.nonempty
  exact PointChart.obstructed.false ((doubled.fixedPoints loose v).symm g)

end FrameChart
end Test

end SHIGURE.AffineReduction
