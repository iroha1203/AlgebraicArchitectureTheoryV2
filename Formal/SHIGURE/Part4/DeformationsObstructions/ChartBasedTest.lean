import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickObstructionTest

/-! # Point fibers for two comparisons on the doubled path -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver Core.Constants
namespace Test
open SquareZero
namespace PointChart

/-- The two named loops form a finite generating set. -/
local instance loops : Finite (Edge Unit) := by
  change Finite (Σ _ : Unit, Σ _ : Unit, Bool)
  infer_instance

/-- There is a single comparison. -/
local instance faces : Finite (compareWith forward).F := inferInstanceAs (Finite Unit)

/-- The common vertex is free. -/
local instance free : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- The common vertex has a finite basis. -/
local instance finite : ∀ x, Module.Finite ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Finite ℤ ℤ)

/-- The point fiber over a specified comparison, with both loops allowed. -/
abbrev Space {a : (signs.extend (ZMod 4)).C2 (compareWith forward)}
    (src : signs.Source modTwo (compareWith forward) a) :=
  let v := src.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
  let x := (src.constants loose).point v
  letI := x.toRingHom.toAlgebra
  letI := (modTwo.comp x).toRingHom.toAlgebra
  let f := Chart.based modTwo x
  FamilyLift.Points f ((universal signs (compareWith forward) loose).represent (ZMod 2)
    (universal_valid _ _ _)) (Comparison.original f src (src.fixed_value loose v))

/-- The identity comparison has a point lift. -/
theorem possible : Nonempty (Space unchanged) := by
  let v := unchanged.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
  apply (unchanged.fixedPoints loose v).nonempty_congr.mpr
  exact ⟨⟨unchanged.lift,fun _ _ => rfl,fun _ _ => zero_add _⟩⟩

/-- The nonzero comparison in the same kernel admits no point lift. -/
theorem obstructed : IsEmpty (Space doubled) := by
  let v := doubled.constants_valid loose (fun _ h => h.elim) (fun _ => rfl) (fun i => i.elim)
  refine ⟨fun g => ?_⟩
  have e := ((doubled.fixedPoints loose v) g).property.2 () 0
  exact invisible.2 (add_right_cancel (e.trans (zero_add _).symm))

end PointChart
end Test

end SHIGURE.AffineReduction
