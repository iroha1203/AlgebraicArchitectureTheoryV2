import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleConstant
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleNerve
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteComplex

/-! # Reading the low terms on the same nerve (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- The idempotent law has no nonzero classes in any degree. -/
theorem trivial (n : ℕ) (x : H nerve (normal e) n) : x = 0 := by
  obtain ⟨z,rfl⟩ := classOf_surjective nerve (normal e) n x
  have h : z = 0 := Subtype.ext (funext fun s => e_trivial _ (z.val s))
  rw [h,map_zero]

/-- A one-position intersection is connected. -/
theorem single (s : Fin 1 → Fin 3) : _root_.IsConnected (region s : Set Point) := by
  have h : (region s : Set Point) = patch (s 0) := by
    ext x
    exact (mem_region s x).trans ⟨fun h => h 0,fun h i => by rwa [show i = 0 by omega]⟩
  rw [h]
  exact connected _

/-- Every two-position intersection is connected, including repetitions. -/
theorem pair (s : Fin 2 → Fin 3) : _root_.IsConnected (region s : Set Point) := by
  have h : (region s : Set Point) = (patch (s 0) : Set Point) ∩ patch (s 1) := by
    ext x
    exact (mem_region s x).trans (Fin.forall_fin_two (p := fun i => x ∈ patch (s i)))
  rw [h]
  exact pair_connected _ _

/-- The coefficient presheaf on the η side of (12.8). -/
abbrev M := normal eta

/-- The actual ordered terms of the full complex. -/
abbrev C := Cochains nerve M

end Cohomology

end SHIGURE.Triangle
