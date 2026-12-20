import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.PrimitiveMaps

/-!
# 定理20.14　端点の交差による辺支持と可視性の表

## Implementation notes

辺の支持を頂点の支持から計算した後で範囲の逆像との交差を調べる。
この順序で求めた条件は、位数二で二つの第二種頂点が同じ支持を持つ場合にも成立する。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
variable {k : ℕ} {closed : Bool}

/-- 定理20.14 の v_i の支持は第一射影で i を読む Source。 -/
theorem tags_v (i : C k) (s : Source k) : s ∈ tags (v i) ↔ s.1 = i := by
  simp [tags, v]

/-- 定理20.14 の w_i の支持は第一射影で i または i+1 を読む Source。 -/
theorem tags_w (i : C k) (s : Source k) : s ∈ tags (w i) ↔ s.1 = i ∨ s.1 = i + 1 := by
  simp [tags, w]

/-- 定理20.14 の a_i の支持の計算。両端の支持の交差は v_i の支持に等しい。 -/
theorem support_a (i : C k) (h : closed = true ∨ i ≠ 0) (s : Source k) :
    s ∈ (fineSupport k closed).e (a i h) ↔ s.1 = i := by
  change s ∈ tags (v i) ∧ s ∈ tags (w i) ↔ _
  rw [tags_v, tags_w]
  exact ⟨And.left, fun hi => ⟨hi, Or.inl hi⟩⟩

/-- 定理20.14 の b_i の支持の計算。両端の支持の交差は v_{i+1} の支持に等しい。 -/
theorem support_b (closed : Bool) (i : C k) (s : Source k) :
    s ∈ (fineSupport k closed).e (b closed i) ↔ s.1 = i + 1 := by
  change s ∈ tags (w i) ∧ s ∈ tags (v (i + 1)) ↔ _
  rw [tags_w, tags_v]
  exact ⟨And.right, fun hi => ⟨Or.inr hi, hi⟩⟩

variable (A : Set (C k)) (i : C k)

/-- 定理20.14 の v_i が選ばれる条件。 -/
theorem visible_v :
    (∃ s, s ∈ tags (v i) ∧ s ∈ read k ⁻¹' A) ↔ i ∈ A := by
  constructor
  · rintro ⟨s, hs, ha⟩
    exact (tags_v i s).mp hs ▸ (show s.1 ∈ A from ha)
  · exact fun hi => ⟨(i, false), (tags_v _ _).mpr rfl, hi⟩

/-- 定理20.14 の w_i が選ばれる条件。 -/
theorem visible_w :
    (∃ s, s ∈ tags (w i) ∧ s ∈ read k ⁻¹' A) ↔ i ∈ A ∨ i + 1 ∈ A := by
  constructor
  · rintro ⟨s, hs, ha⟩
    change s.1 ∈ A at ha
    rcases (tags_w i s).mp hs with h | h
    · exact Or.inl (h ▸ ha)
    · exact Or.inr (h ▸ ha)
  · rintro (hi | hj)
    · exact ⟨(i, false), (tags_w _ _).mpr (Or.inl rfl), hi⟩
    · exact ⟨(i + 1, false), (tags_w _ _).mpr (Or.inr rfl), hj⟩

/-- 定理20.14 の a_i が存在するときに選ばれる条件。 -/
theorem visible_a (h : closed = true ∨ i ≠ 0) :
    (∃ s, s ∈ (fineSupport k closed).e (a i h) ∧ s ∈ read k ⁻¹' A) ↔ i ∈ A := by
  simp only [support_a, ← tags_v i]
  exact visible_v A i

/-- 定理20.14 の b_i が選ばれる条件。 -/
theorem visible_b (closed : Bool) :
    (∃ s, s ∈ (fineSupport k closed).e (b closed i) ∧ s ∈ read k ⁻¹' A) ↔ i + 1 ∈ A := by
  simp only [support_b, ← tags_v (i + 1)]
  exact visible_v A (i + 1)

end SHIGURE.LawSupport.Cycle
