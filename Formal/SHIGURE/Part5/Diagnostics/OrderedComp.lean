import Formal.SHIGURE.Part5.Diagnostics.OrderedCells

/-!
# 構成16.2a　昇順セルの恒等細分・合成・名前替え

## Implementation notes

命題16.2 の比較の合成に使うため、辺と面の退化も含めて `CellMap` の等式を示す。
粗側で像が狭義昇順なら、外側の写像の弱単調性から中間の像も狭義昇順となる。
したがってセル像の等式には内側の写像の弱単調性を要しない。
-/

universe u
namespace SHIGURE.Diagnostic.Ordered

variable {I J K : Type u} [LinearOrder I] [Finite I] [LinearOrder J] [Finite J]
  [LinearOrder K] [Finite K]

/-- 構成16.2a の有限全順序添字で、恒等細分の `map` を命題16.2 の恒等対応に同定する。 -/
theorem map_id (I : Type u) [LinearOrder I] [Finite I] :
    map (id : I → I) = CellMap.identity (cells I) := by
  apply CellMap.ext
  · rfl
  · funext e
    simp only [map_e, id_eq, dif_pos e.property]
    rfl
  · funext f
    simp only [map_f, id_eq, dif_pos f.property]
    rfl

/-- 構成16.2a の三段階細分で `map` が命題16.2 の合成を保つ。
有限全順序と中間から粗側への弱単調性は同構成の入力。 -/
theorem map_comp {a : J → I} (ha : Monotone a) (b : K → J) :
    map (a ∘ b) = (map b).thenMap (map a) := by
  apply CellMap.ext
  · rfl
  · funext e
    rw [CellMap.thenMap_e, map_e b]
    by_cases h : b e.val.1 < b e.val.2
    · rw [dif_pos h, Option.bind_some]
      rfl
    · rw [dif_neg h, map_e]
      apply dif_neg
      exact fun h' => h (ha.reflect_lt h')
  · funext f
    rw [CellMap.thenMap_f, map_f b]
    by_cases h : b f.val.1 < b f.val.2.1 ∧ b f.val.2.1 < b f.val.2.2
    · rw [dif_pos h, Option.bind_some]
      rfl
    · rw [dif_neg h, map_f]
      apply dif_neg
      exact fun h' => h ⟨ha.reflect_lt h'.1, ha.reflect_lt h'.2⟩

/-- 構成16.2a の完全な名前替えで有限添字と順序を一緒に運ぶとき、
順序同型による `map` の後に逆写像を適用すると元の全セルが復元される。 -/
theorem map_thenMap_symm (e : J ≃o I) :
    (map e).thenMap (map e.symm) = CellMap.identity (cells J) := by
  rw [← map_comp e.symm.monotone, show e.symm ∘ e = id from funext e.symm_apply_apply, map_id]

/-- 構成16.2a の完全な名前替えで有限添字と順序を一緒に運ぶとき、
順序同型の逆写像から始める `map` の合成は移動先の恒等対応になる。 -/
theorem map_symm_thenMap (e : J ≃o I) :
    (map e.symm).thenMap (map e) = CellMap.identity (cells I) :=
  map_thenMap_symm e.symm

end SHIGURE.Diagnostic.Ordered
