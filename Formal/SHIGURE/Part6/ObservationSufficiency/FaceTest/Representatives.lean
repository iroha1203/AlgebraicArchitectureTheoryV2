import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Closed
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap

/-!
# 20.6 節　比較が送る一次の類

## Implementation notes

第 V 部の `mapCocycle` で像の閉性を得て、辺関数としての値を
`pull` に置き換える。この順序なら代表の選択や面の退化に依存せず
`homologyMap` に関する条件を連立方程式へ渡せる。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic HomologicalComplex
universe u r

variable (k : Type r) [Field k] {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 20.6 節で判定する命題16.2 の一次比較。 -/
noncomputable abbrev comparison :=
  (homologyMap (Three.map (m.shortMap k hm)) 1).hom

/-- 比較が送る閉元の値は辺の対応のみで計算できる。 -/
theorem image_val (x : LinearMap.ker ((M.cochains k).d 1 (1+1)).hom) :
    (mapCocycle (Three.map (m.shortMap k hm)) 1 x).val = pull k m x.val := by
  rw [mapCocycle_val, Three.map_f_one, pull_eq k m hm]
  rfl

/-- 一次比較は閉元の像の類を与える。 -/
theorem comparison_class (x : LinearMap.ker ((M.cochains k).d 1 (1+1)).hom) :
    comparison k m hm (classOf (M.cochains k) 1 x) =
      classOf (K.cochains k) 1 (mapCocycle (Three.map (m.shortMap k hm)) 1 x) :=
  homologyMap_classOf (Three.map (m.shortMap k hm)) 1 x

/-- 一次比較が零に送る類を、細側の零次補正を使って判定する。 -/
theorem image_zero (x : LinearMap.ker ((M.cochains k).d 1 (1+1)).hom) :
    comparison k m hm (classOf (M.cochains k) 1 x) = 0 ↔
      ∃ a, d₀ k K a = pull k m x.val := by
  rw [comparison_class, class_zero k K, image_val]

/-- 一次比較の像と指定された類との一致を、細側の零次補正を使って判定する。 -/
theorem image_eq (x : LinearMap.ker ((M.cochains k).d 1 (1+1)).hom)
    (z : LinearMap.ker ((K.cochains k).d 1 (1+1)).hom) :
    comparison k m hm (classOf (M.cochains k) 1 x) = classOf (K.cochains k) 1 z ↔
      ∃ a, d₀ k K a + pull k m x.val = z.val := by
  rw [comparison_class, class_eq k K, image_val]
  exact exists_congr fun _ => eq_sub_iff_add_eq

end SHIGURE.LawSupport.FaceTest
