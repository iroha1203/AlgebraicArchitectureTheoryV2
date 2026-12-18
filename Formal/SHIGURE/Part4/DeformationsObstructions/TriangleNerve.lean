import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleOpen

/-! # All ordered intersections as products over the six-point space (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace

/-- The overlap with its canonical map to the full space. -/
def piece {n : ℕ} (s : Fin (n + 1) → Fin 3) : Over W :=
  Over.mk (homOfLE (show region s ≤ W from le_top))

/-- The inclusion into one member of the tuple. -/
def proj {n : ℕ} (s : Fin (n + 1) → Fin 3) (i : Fin (n + 1)) : piece s ⟶ U (s i) :=
  Over.homMk (homOfLE (show region s ≤ patch (s i) from
    fun x h => (mem_region s x).mp h i)) (Subsingleton.elim _ _)

/-- The common inclusion at the apex of any cone. -/
def lift {n : ℕ} (s : Fin (n + 1) → Fin 3) (c : Fan (U ∘ s)) : c.pt ⟶ piece s :=
  Over.homMk (homOfLE (show c.pt.left ≤ region s from
    fun x h => (mem_region s x).mpr fun i => (c.proj i).left.le h)) (Subsingleton.elim _ _)

/-- Actual products for the nerve, also for tuples with repeated entries. -/
def nerve : SiteCech.Nerve U where
  obj s := piece s
  proj s := proj s
  limit s := mkFanLimit _ (lift s)
    (by intro c i; ext; exact Subsingleton.elim _ _)
    (by intro c m h; ext; exact Subsingleton.elim _ _)

end SHIGURE.Triangle
