import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstantsTest

/-! # An actual point and a non-point of the fixed ring in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver Core.Constants
namespace Test
namespace FixedChart

/-- The quiver has two differently named loops. -/
local instance onlyLoops : Finite (Edge Unit) := by
  change Finite (Σ _ : Unit, Σ _ : Unit, Bool)
  infer_instance

/-- The sole face compares two copies of the same path. -/
local instance oneFace : Finite (compareWith forward).F := inferInstanceAs (Finite Unit)

/-- Free vertex in the local comparison test. -/
local instance testFree : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- Vertex of finite rank in the local comparison test. -/
local instance testFinite : ∀ x, Module.Finite ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Finite ℤ ℤ)

/-- The trivial comparison is represented over the larger test ring. -/
theorem has_point :
    ∃ f : FixedRing signs (compareWith forward) fixedPath →ₐ[ℤ] ZMod 4,
      (universal signs (compareWith forward) fixedPath).map f = data 0 :=
  ⟨_,(data 0).recover accepted⟩

/-- No algebra map realizes the inconsistent infinitesimal comparison. -/
theorem no_point (f : FixedRing signs (compareWith forward) fixedPath →ₐ[ℤ] ZMod 4) :
    (universal signs (compareWith forward) fixedPath).map f ≠ data (two.val ⊗ₜ[ℤ] (1 : ℤ)) := by
  intro h
  apply rejected
  rw [← h]
  exact valid_map f _ (universal_valid _ _ _)

end FixedChart
end Test

end SHIGURE.AffineReduction
