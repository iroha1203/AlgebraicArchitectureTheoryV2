import Formal.SHIGURE.Part5.Transport.SectionDefect

/-!
# 第15章 §15.5　持ち上げの規格化と群切断の判定

## Implementation notes

全射の右逆写像を `f` とし、各値に右から `(f 1)⁻¹` を掛けて規格化する。
これにより単位元かどうかの判定を使わずに持ち上げを選べる。
群切断の存在だけでは選んだ持ち上げの合成保存を判定できないので、
Mathlib の `Splitting.toSection` で元の選択と一致することを要求する。
-/

namespace SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (hπ : Function.Surjective π)

/-- 第15章 §15.5 の選択の存在。本文の全射準同型から単位を保つ切断を構成する。 -/
theorem exists_normalized_section : ∃ s : (extension π hπ).Section, s 1 = 1 := by
  obtain ⟨f, hf⟩ := hπ.hasRightInverse
  refine ⟨⟨fun x ↦ f x * (f 1)⁻¹, ?_⟩, mul_inv_cancel (f 1)⟩
  intro x
  change π (f x * (f 1)⁻¹) = x
  rw [map_mul, map_inv, hf x, hf 1, inv_one, mul_one]

variable {π hπ} (s : (extension π hπ).Section)

/-- 第15章 §15.5 の `defect` の API 補題。任意の持ち上げ選択について、
一対でのずれの消滅をその対での積の保存に移す。 -/
theorem defect_eq_one_iff (x y : Q) : defect s x y = 1 ↔ s (x * y) = s x * s y := by
  rw [Subtype.ext_iff, defect_val]
  exact mul_inv_eq_one.trans eq_comm

/-- 第15章 §15.5 の `defect` の API 補題。本文の規格化から左単位での消滅を得る。 -/
theorem defect_one_left (h1 : s 1 = 1) (x : Q) : defect s 1 x = 1 := by
  rw [defect_eq_one_iff, one_mul, h1, one_mul]

/-- 第15章 §15.5 の `defect` の API 補題。本文の規格化から右単位での消滅を得る。 -/
theorem defect_one_right (h1 : s 1 = 1) (x : Q) : defect s x 1 = 1 := by
  rw [defect_eq_one_iff, mul_one, h1, mul_one]

/-- 第15章 §15.5 の群切断の判定。本文の全射と規格化された選択に対し、
全対でずれが消えることと、その選択が群切断をなすことは同値である。 -/
theorem defect_eq_one_iff_exists_splitting (h1 : s 1 = 1) :
    (∀ x y, defect s x y = 1) ↔ ∃ t : (extension π hπ).Splitting, t.toSection = s := by
  constructor
  · intro h
    exact ⟨{ toFun := s
             map_one' := h1
             map_mul' := fun x y ↦ (defect_eq_one_iff s x y).mp (h x y)
             rightInverse_rightHom := s.rightInverse_rightHom }, rfl⟩
  · rintro ⟨t, rfl⟩ x y
    exact (defect_eq_one_iff t.toSection x y).mpr (map_mul t x y)

end SHIGURE.Transport.Lifting
