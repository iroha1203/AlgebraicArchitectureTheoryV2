import Formal.SHIGURE.Part4.DeformationsObstructions.FutureFiber

/-! # The second and third order tests in Example 12.22 -/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open Jet
variable (k : Type u) [CommRing k]

/-- Every second-order extension works, in particular the parameter itself. -/
theorem second :
    (∃ y : RingAt k 3, reduce k y = eps k 2 ∧ y ^ 3 = 0) ∧
    ∀ y : RingAt k 3, reduce k y = eps k 2 → y ^ 3 = 0 :=
  ⟨⟨eps k 3, reduce_eps k, eps_pow k 3⟩,fun _ hy => Jet.lift_cube k hy⟩

/-- The third-order coefficient cannot cancel in any characteristic. -/
theorem third [Nontrivial k] (x : RingAt k 4) (hx : reduce k (lower k x) = eps k 2) :
    x ^ 3 = eps k 4 ^ 3 ∧ x ^ 3 ≠ 0 := by
  obtain ⟨a,b,rfl⟩ := (fiber k x).mp hx
  rw [series_cube]
  refine ⟨rfl, fun h => one_ne_zero (α := k) (top_injective k 3 ?_)⟩
  simp [h]

/-- No choice of intermediate extension can lift through the next stage. -/
theorem impossible [Nontrivial k] :
    ¬ ∃ x : RingAt k 4, reduce k (lower k x) = eps k 2 ∧ x ^ 3 = 0 := by
  rintro ⟨x,h,e⟩
  exact (third k x h).2 e

end SHIGURE.Future
