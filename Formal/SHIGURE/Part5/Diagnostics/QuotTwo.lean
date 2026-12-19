import Formal.SHIGURE.Part5.Diagnostics.QuotMap

/-!
# 定理16.6　退化部分への制限の二次の核

## Implementation notes

退化二鎖の二つの直和因子でそれぞれ基底を評価する。構成16.5 の Ψ は離散集合なので、
写る細面での値をそのまま順像係数に用いる。同じ粗面に写る細面同士の値の一致は要らない。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の `ρ₂` の評価補題。構成16.5 の垂直面の出現を第1因子の基底に取る。 -/
theorem ρ₂_vertical (z : K.F → ℚ) (f : VerticalFace m) :
    ρ₂ m z (single f 1, 0) = z f.val := by
  rw [restrictDual_apply, i₂_apply, joinFace_v]
  simp

/-- 定理16.6 の `ρ₂` の評価補題。構成16.5 の混在面の出現を第2因子の基底に取る。 -/
theorem ρ₂_mixed (z : K.F → ℚ) (f : MixedFace m) :
    ρ₂ m z (0, single f 1) = z f.val := by
  rw [restrictDual_apply, i₂_apply, joinFace_m]
  simp

/-- 定理16.6 の証明第1段階の二次の核の判定。§16.3 の任意の細面関数に対し、
命題16.2 の対応で退化する面を辺 02 の像の有無で二分し、両因子での消滅を調べる。 -/
theorem ρ₂_eq_zero_iff (z : K.F → ℚ) :
    ρ₂ m z = 0 ↔ ∀ f : K.F, m.f f = none → z f = 0 := by
  constructor
  · intro h f hf
    by_cases he : m.e (K.e02 f) = none
    · exact (ρ₂_vertical m z ⟨f, hf, he⟩).symm.trans (LinearMap.congr_fun h _)
    · exact (ρ₂_mixed m z ⟨f, hf, Option.ne_none_iff_isSome.mp he⟩).symm.trans
        (LinearMap.congr_fun h _)
  · intro h
    apply LinearMap.prod_ext
    · apply (llift ℚ ℚ ℚ (VerticalFace m)).symm.injective
      funext f
      rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, LinearMap.inl_apply,
        ρ₂_vertical, h _ f.property.1]
      rfl
    · apply (llift ℚ ℚ ℚ (MixedFace m)).symm.injective
      funext f
      rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, LinearMap.inr_apply,
        ρ₂_mixed, h _ f.property.1]
      rfl

/-- 定理16.6 の短完全列の二次の中央での完全性。命題16.2 の整合性のもとで
構成16.5 の各 Ψ 上の関数を退化面で零に延長すると、ちょうど制限の核を得る。 -/
theorem two_preimage (z : K.F → ℚ) :
    ρ₂ m z = 0 ↔ ∃ y : Tiles m → ℚ, (eps m hm).f 2 y = z := by
  rw [ρ₂_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun b => z b.2.val, ?_⟩
    funext f
    rw [eps_two]
    cases hf : m.f f with
    | none => rw [sendFace_none m f hf, h f hf]; rfl
    | some b => rw [sendFace_some m f b hf]; rfl
  · rintro ⟨y, rfl⟩ f hf
    rw [eps_two, sendFace_none m f hf]
    rfl

end SHIGURE.Diagnostic.Image
