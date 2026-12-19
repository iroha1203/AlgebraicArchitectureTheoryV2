import Formal.SHIGURE.Part5.Diagnostics.ImageIndices

/-!
# 構成16.5　粗辺上の持ち上げグラフ

## Implementation notes

混在面の辺を e02 から残る非退化辺へ向ける。連結性には向きを使わず、行列では終点から始点を引く。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

variable {e : M.E}

/-- 構成16.5 の混在面の正符号の側で粗辺に写る出現。 -/
def other (f : OverMixed m e) : OverEdge m e := by
  classical
  exact if h : m.e (K.e01 f.val) = none then
    ⟨K.e12 f.val, ((mixed_cases m hm f).resolve_right fun h' => by
      have p := h'.1; rw [h] at p; contradiction).2⟩
  else ⟨K.e01 f.val, ((mixed_cases m hm f).resolve_left fun h' => h h'.1).1⟩

/-- 構成16.5 で e01 が退化すれば e12 が残る。 -/
theorem other_left (f : OverMixed m e) (h : m.e (K.e01 f.val) = none) :
    (other m hm f).val = K.e12 f.val := by
  classical
  rw [other, dif_pos h]

/-- 構成16.5 で e01 が写ればこの辺が残る。 -/
theorem other_right (f : OverMixed m e) (h : m.e (K.e01 f.val) = some e) :
    (other m hm f).val = K.e01 f.val := by
  classical
  rw [other, dif_neg (show m.e (K.e01 f.val) ≠ none by rw [h]; simp)]

/-- 構成16.5 の粗辺上のグラフ。混在面の出現を辺として重複も保つ。 -/
def gamma (e : M.E) : Cells.{u} where
  V := OverEdge m e
  E := OverMixed m e
  F := PEmpty
  s f := ⟨K.e02 f.val,f.property.2⟩
  t := other m hm
  e01 := PEmpty.elim
  e02 := PEmpty.elim
  e12 := PEmpty.elim
  v0 f := f.elim
  v1 f := f.elim
  v2 f := f.elim

end SHIGURE.Diagnostic.Image
