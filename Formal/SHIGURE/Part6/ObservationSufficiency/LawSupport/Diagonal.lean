import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Difference

/-!
# 例20.15　零次差制限の像と対角部分空間

## Implementation notes

細かい側の交差の二座標を区別する関数として、第二成分から第一成分を引く。
その核を定理16.24 の実際の差制限の像と照合し、後の余核の同型に使う。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 で交差の二座標の差を取る線形写像。 -/
def residual : ((fineMeet k).complex Λ).homology 0 →ₗ[Λ] Λ :=
  (LinearMap.snd Λ Λ Λ - LinearMap.fst Λ Λ Λ).comp (meetCoord k Λ).toLinearMap

/-- 例20.15 の二座標を指定したときの差。 -/
theorem residual_value (x y : Λ) :
    residual k Λ ((meetCoord k Λ).symm (x, y)) = y - x := by
  change (meetCoord k Λ ((meetCoord k Λ).symm (x, y))).2 -
    (meetCoord k Λ ((meetCoord k Λ).symm (x, y))).1 = _
  rw [LinearEquiv.apply_symm_apply]

/-- 例20.15 の交差で第二成分だけを指定すれば任意の差が得られる。 -/
theorem residual_surjective : Function.Surjective (residual k Λ) := by
  intro x
  refine ⟨(meetCoord k Λ).symm (0, x), ?_⟩
  rw [residual_value, sub_zero]

/-- 例20.15 の細かい側の差制限の像は対角部分空間。 -/
theorem range_diagonal (z : ((fineMeet k).complex Λ).homology 0) :
    z ∈ (rFine k Λ).range ↔ (meetCoord k Λ z).2 = (meetCoord k Λ z).1 := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (localPair k Λ).surjective t
    rw [fine_difference]
  · intro h
    refine ⟨localPair k Λ ((meetCoord k Λ z).1, 0), (meetCoord k Λ).injective ?_⟩
    rw [fine_difference, sub_zero]
    exact Prod.ext rfl h.symm

/-- 例20.15 の余核の同定に使う完全性。 -/
theorem range_residual : (rFine k Λ).range = (residual k Λ).ker := by
  ext z
  rw [range_diagonal, LinearMap.mem_ker]
  exact sub_eq_zero.symm

end
end SHIGURE.LawSupport.Cycle
