import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLow
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLow

/-! # Writing functions of labels as ordered Čech cochains (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- The cochain which takes a constant value on each intersection. -/
def write (n : ℕ) : ((Fin (n+1) → Fin 3) → ZMod 2) →+ C n where
  toFun a s := constant (region s) (a s)
  map_zero' := funext fun _ => map_zero _
  map_add' a b := funext fun s => map_add (constant (region s)) (a s) (b s)

/-- Reading a constant after dropping a position. -/
theorem component_write {n : ℕ} (a : (Fin (n+1) → Fin 3) → ZMod 2)
    (s : Fin (n+2) → Fin 3) (i : Fin (n+2)) :
    component nerve M s i (write n a) = constant (region s) (a (Nerve.face s i)) :=
  constant_map (nerve.omitAt s i).left _

/-- On connected overlaps in a given degree there is no loss of coordinates. -/
theorem write_bijective (n : ℕ)
    (h : ∀ s : Fin (n+1) → Fin 3, _root_.IsConnected (region s : Set Point)) :
    Function.Bijective (write n) := by
  constructor
  · intro a b e
    exact funext fun s => (constant_bijective (h s)).injective (congrFun e s)
  · intro z
    choose a ha using fun s => (constant_bijective (h s)).surjective (z s)
    exact ⟨a,funext ha⟩

/-- All ordered pair cochains are specified by scalar entries. -/
def pairs : ((Fin 2 → Fin 3) → ZMod 2) ≃+ C 1 :=
  AddEquiv.ofBijective _ (write_bijective 1 pair)

end Cohomology

end SHIGURE.Triangle
