import Formal.SHIGURE.Part5.Diagnostics.OrderedCells

/-!
# 構成16.2a　昇順の交差添字の細分と命題16.2 の整合性

## Implementation notes

構成16.2a の有限全順序と添字写像を使う。像が残る場合は粗セルの添字列で
その出現を指定できる。退化の判定には本文の弱単調性を用い、隣接する像の一致を調べる。
退化面では三辺の像を個別に求め、命題16.2 の自由整数加群で符号付きの和を計算する。
係数環を固定してから零性を調べると、整数上の条件を検査できない場合がある。
-/

universe u
namespace SHIGURE.Diagnostic.Ordered

variable {I J : Type u} [LinearOrder I] [Finite I] [LinearOrder J] [Finite J]
  {a : J → I}

/-- 構成16.2a の辺の像を両端から特定する API。粗辺の狭義不等式は部分型から得る。 -/
theorem map_e_eq_some_iff (a : J → I) (e : Edge J) (b : Edge I) :
    (map a).e e = some b ↔ (a e.val.1, a e.val.2) = b.val := by
  rw [map_e]
  split_ifs with h
  · rw [Option.some.injEq]
    exact Subtype.ext_iff
  · constructor
    · intro he
      cases he
    · intro he
      have hb := b.property
      rw [← he] at hb
      exact (h hb).elim

/-- 構成16.2a の面の像を三頂点から特定する API。粗面の昇順性は部分型から得る。 -/
theorem map_f_eq_some_iff (a : J → I) (f : Face J) (b : Face I) :
    (map a).f f = some b ↔ (a f.val.1, a f.val.2.1, a f.val.2.2) = b.val := by
  rw [map_f]
  split_ifs with h
  · rw [Option.some.injEq]
    exact Subtype.ext_iff
  · constructor
    · intro hf
      cases hf
    · intro hf
      have hb := b.property
      rw [← hf] at hb
      exact (h hb).elim

/-- 構成16.2a の弱単調性の下で、辺の退化を両端の像の一致で判定する API。 -/
theorem map_e_eq_none_iff (ha : Monotone a) (e : Edge J) :
    (map a).e e = none ↔ a e.val.1 = a e.val.2 := by
  rw [map_e]
  rcases (ha e.property.le).eq_or_lt with h | h
  · rw [dif_neg (not_lt_of_ge h.ge)]
    exact iff_of_true rfl h
  · rw [dif_pos h]
    exact iff_of_false (by intro he; cases he) h.ne

/-- 構成16.2a の弱単調性の下で、面の退化を隣接する像の一致で判定する API。 -/
theorem map_f_eq_none_iff (ha : Monotone a) (f : Face J) :
    (map a).f f = none ↔ a f.val.1 = a f.val.2.1 ∨ a f.val.2.1 = a f.val.2.2 := by
  rw [map_f]
  split_ifs with h
  · exact iff_of_false (by intro hf; cases hf) (not_or.mpr ⟨h.1.ne, h.2.ne⟩)
  · refine iff_of_true rfl ?_
    by_contra! hn
    exact h ⟨(ha f.property.1.le).lt_of_ne hn.1, (ha f.property.2.le).lt_of_ne hn.2⟩

/-- 構成16.2a の退化面の三分類。弱単調性と面の退化から、残る粗辺の出現も特定する。 -/
theorem edges_of_map_f_eq_none (ha : Monotone a) (f : Face J) (hf : (map a).f f = none) :
    (∃ b : Edge I, (map a).e ((cells J).e01 f) = none ∧
      (map a).e ((cells J).e02 f) = some b ∧ (map a).e ((cells J).e12 f) = some b) ∨
    (∃ b : Edge I, (map a).e ((cells J).e01 f) = some b ∧
      (map a).e ((cells J).e02 f) = some b ∧ (map a).e ((cells J).e12 f) = none) ∨
    ((map a).e ((cells J).e01 f) = none ∧ (map a).e ((cells J).e02 f) = none ∧
      (map a).e ((cells J).e12 f) = none) := by
  rcases (ha f.property.1.le).eq_or_lt with h01 | h01
  · rcases (ha f.property.2.le).eq_or_lt with h12 | h12
    · exact .inr (.inr ⟨(map_e_eq_none_iff ha _).mpr h01,
        (map_e_eq_none_iff ha _).mpr (h01.trans h12), (map_e_eq_none_iff ha _).mpr h12⟩)
    · left
      refine ⟨⟨(_, _), h12⟩, (map_e_eq_none_iff ha _).mpr h01,
        (map_e_eq_some_iff a _ _).mpr ?_, (map_e_eq_some_iff a _ _).mpr rfl⟩
      exact Prod.ext h01 rfl
  · have h12 := ((map_f_eq_none_iff ha f).mp hf).resolve_left h01.ne
    right
    left
    refine ⟨⟨(_, _), h01⟩, (map_e_eq_some_iff a _ _).mpr rfl,
      (map_e_eq_some_iff a _ _).mpr ?_, (map_e_eq_none_iff ha _).mpr h12⟩
    exact Prod.ext rfl h12.symm

/-- 構成16.2a の主張のうち命題16.2 の条件 1・2。有限全順序と本文の弱単調性から導く。 -/
theorem map_compatible (ha : Monotone a) : (map a).Compatible where
  edge e b h := Prod.mk.inj ((map_e_eq_some_iff a e b).mp h)
  collapse e h := (map_e_eq_none_iff ha e).mp h
  face f b h := by
    obtain ⟨h0, h12⟩ := Prod.mk.inj ((map_f_eq_some_iff a f b).mp h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    exact ⟨(map_e_eq_some_iff a _ _).mpr (Prod.ext h0 h1),
      (map_e_eq_some_iff a _ _).mpr (Prod.ext h0 h2),
      (map_e_eq_some_iff a _ _).mpr h12⟩
  cancel f h := by
    rcases edges_of_map_f_eq_none ha f h with ⟨b, h01, h02, h12⟩ |
      ⟨b, h01, h02, h12⟩ | ⟨h01, h02, h12⟩ <;> rw [h01, h02, h12] <;> simp

end SHIGURE.Diagnostic.Ordered
