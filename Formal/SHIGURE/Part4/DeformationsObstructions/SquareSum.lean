import Formal.SHIGURE.Part4.DeformationsObstructions.SquareDelta
import Mathlib.Tactic.Abel

/-! # The signed sum on the four shared vertices -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

open CategoryTheory Opposite
variable (m : ℕ)

/-- Three terms follow the ordered direction, the closing one is reversed. -/
def total : (Fin 4 → ZMod m) →+ ZMod m where
  toFun r := r 0 + r 1 + r 2 - r 3
  map_zero' := by simp
  map_add' r t := by simp only [Pi.add_apply]; abel

/-- Evaluation in the order chosen in the text. -/
theorem total_apply (r : Fin 4 → ZMod m) :
    total m r = r 0 + r 1 + r 2 - r 3 := rfl

/-- Actual coboundaries have signed sum zero. -/
theorem total_delta [NeZero m] (b : Cochains (coeff m) 0) :
    total m (edges m (delta (coeff m) 0 b)) = 0 := by
  obtain ⟨a,c,d,e⟩ := four_differences m b
  rw [total_apply,a,c,d,e]
  abel

/-- Every residue is obtained even if only the closing entry may vary. -/
theorem total_onto : Function.Surjective (total m) := by
  intro x
  refine ⟨fun i => if i = 3 then -x else 0,?_⟩
  simp [total_apply]

end SHIGURE.Rotation.Square
