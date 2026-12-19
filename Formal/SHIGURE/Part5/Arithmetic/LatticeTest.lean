import Formal.SHIGURE.Part5.Arithmetic.LatticeSaturated
import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume

/-!
# 補題C.6　空基底と整数倍の検査

## Implementation notes

同じ整数群の部分群に対して非零整数倍の条件を肯否の両側から確認する。体積は空基底に加え、実直線で長さ 2 のベクトルを検査する。
-/

open Module Submodule
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

/-- 補題C.6 の整数群全体は飽和しており商は無ねじれ。 -/
theorem top_saturated :
    Saturated (⊤ : Submodule ℤ ℤ) ∧ Module.IsTorsionFree ℤ (ℤ ⧸ (⊤ : Submodule ℤ ℤ)) := by
  have h : Saturated (⊤ : Submodule ℤ ℤ) := fun _ _ _ _ => Submodule.mem_top
  exact ⟨h, (saturated_iff _).mp h⟩

/-- 補題C.6 で二倍の部分群は飽和していない。 -/
theorem double_not_saturated : ¬ Saturated (Submodule.span ℤ {(2 : ℤ)}) := by
  intro h
  have ht : (1 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ)} :=
    h 2 (by decide) 1 (by
      rw [smul_eq_mul, mul_one]
      exact Submodule.subset_span rfl)
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp ht
  change m * 2 = 1 at hm
  omega

/-- 補題C.6 の零格子の体積。 -/
theorem zero_volume : volume (⊥ : Submodule ℤ ℝ) = 1 := volume_zero _

/-- 補題C.6 の実直線での二倍の基底体積。 -/
theorem double_content : content (fun _ : Fin 1 => (2 : ℝ)) = 2 := by
  rw [content_eq, Matrix.det_fin_one, Matrix.gram_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  norm_num

end SHIGURE.IntegerRegulator.Lattice
