import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLabels

/-! # The equation on each ordered triple (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- Constant coefficients are detected by any point of the open. -/
theorem constant_zero (A : Opens Point) (a : ZMod 2) :
    constant A a = 0 ↔ ∀ _ : A, a = 0 := by
  change line A (const A a) = 0 ↔ _
  rw [← map_zero (line A),(line A).injective.eq_iff]
  exact ⟨fun h x => congrArg (eval x) h,fun h => ext h⟩

/-- The signed expression in the ordered positions. -/
def discrepancy (a : Array1) (i j k : Fin 3) : ZMod 2 := a j k - a i k + a i j

/-- The supplied differential has the ordinary ordered signs. -/
theorem triple (a : Array1) (s : Fin 3 → Fin 3) :
    delta nerve M 1 (table a) s = constant (region s) (discrepancy a (s 0) (s 1) (s 2)) := by
  change delta nerve M 1 (write 1 (arrayEquiv a)) s = _
  rw [delta_one,component_write,component_write,component_write,discrepancy,map_add,map_sub]
  rfl

end Cohomology

end SHIGURE.Triangle
