import Formal.SHIGURE.Part5.Diagnostics.CellMapComp

/-!
# 構成16.5　退化面の三つの型

## Implementation notes

命題16.2 の退化条件を整数で数え、残った二辺の一致を自由基底の各座標から導く。セルの出現には相異性を課さない。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 で使う自由整数基底の単射性。 -/
private theorem single_eq {X : Type*} {x y : X}
    (h : Finsupp.single x (1 : ℤ) = Finsupp.single y 1) : x = y := by
  by_contra ne
  simpa [Finsupp.single_apply, ne, Ne.symm ne] using DFunLike.congr_fun h x

/-- 構成16.5 の三つの型。命題16.2 の整数零和に全ての出現を 1 と数える写像を適用する。 -/
theorem cancel_cases {X : Type*} {a b c : Option X}
    (h : CellMap.atom ℤ a - CellMap.atom ℤ b + CellMap.atom ℤ c = 0) :
    (a = none ∧ b = none ∧ c = none) ∨
    (∃ e, a = none ∧ b = some e ∧ c = some e) ∨
    (∃ e, a = some e ∧ b = some e ∧ c = none) := by
  have count := CellMap.map_cancel (fun _ => (1 : ℤ)) h
  cases a <;> cases b <;> cases c <;> simp at count
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · rw [CellMap.atom_none, zero_sub, neg_add_eq_zero] at h
    exact Or.inr (Or.inl ⟨_,rfl,rfl,congrArg some (single_eq h).symm⟩)
  · rw [CellMap.atom_none, add_zero, sub_eq_zero] at h
    exact Or.inr (Or.inr ⟨_,congrArg some (single_eq h),rfl,rfl⟩)

include hm in
/-- 構成16.5 の退化面分類を実際のセル対応へ適用する。 -/
theorem face_cases (f : K.F) (h : m.f f = none) :
    (m.e (K.e01 f) = none ∧ m.e (K.e02 f) = none ∧ m.e (K.e12 f) = none) ∨
    (∃ e, m.e (K.e01 f) = none ∧ m.e (K.e02 f) = some e ∧ m.e (K.e12 f) = some e) ∨
    (∃ e, m.e (K.e01 f) = some e ∧ m.e (K.e02 f) = some e ∧ m.e (K.e12 f) = none) :=
  cancel_cases (hm.cancel f h)

end SHIGURE.Diagnostic.Image
