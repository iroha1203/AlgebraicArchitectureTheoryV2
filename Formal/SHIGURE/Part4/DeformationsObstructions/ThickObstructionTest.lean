import Formal.SHIGURE.Part4.DeformationsObstructions.ThickObstruction
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScopeTest

/-! # Detecting the specified affine discrepancy in the shifted group (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero

/-- The same two loop operations can now vary on every edge. -/
def loose : Layout (compareWith forward) where
  P := {
    vertices := ∅
    edges := ∅
    faces := ∅
    triples := ∅
    edge := fun _ h => False.elim h
    face := fun _ h => False.elim h
    triple := fun _ h => False.elim h
  }
  candidates := ∅
  outside _ h := h.elim

/-- The vertex group in this test is free over the ground ring. -/
local instance testFree : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- Keeping the identity comparison gives zero class for the frozen lifts. -/
theorem shifted_zero :
    unchanged.classD frozen ∅ (fun _ _ _ => zero_add _) (fun _ => rfl)
      (fun i => i.elim) = 0 :=
  (unchanged.classD_zero frozen ∅ _ _ _).mpr ⟨originalLift⟩

/-- Even with every edge available, a nontrivial comparison from a path
to itself gives a nonzero class in degree one of the deformation complex. -/
theorem shifted_nonzero :
    doubled.classD loose Set.univ (fun _ h => h.elim) (fun _ => rfl)
      (fun i => i.elim) ≠ 0 := by
  rw [Ne,doubled.classD_zero]
  rintro ⟨g⟩
  have e := g.property.2 () 0
  exact invisible.2 (add_right_cancel (e.trans (zero_add _).symm))

end Test

end SHIGURE.AffineReduction
