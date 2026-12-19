import Formal.SHIGURE.Part5.Diagnostics.ImageSliceComplex

/-!
# 構成16.5　制限と分解の両射の自然性

## Implementation notes

セル上で二つの正方形を確かめ、命題16.2 の合成則で複体に移す。退化した出現を含むので辺・面の像を場合分けする。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M K' M' : Cells.{u}} {m : CellMap K M} {n : CellMap K' M'}
namespace Slice
variable (r : Slice m n) (hm : m.Compatible) (hn : n.Compatible)

/-- 構成16.5 の粗側への射影は制限と可換。 -/
theorem keep_project :
    (r.keep hm hn).map.thenMap (project n hn) = (project m hm).thenMap r.j.map := by
  apply CellMap.ext <;> rfl

/-- 構成16.5 の細側から成分への対応は制限と可換。 -/
theorem factor_keep :
    (factor m hm).thenMap (r.keep hm hn).map = r.i.map.thenMap (factor n hn) := by
  apply CellMap.ext
  · exact funext (r.vertices_mark hm hn)
  · funext a
    change (sendEdge m hm a).bind _ = sendEdge n hn (r.i.e a)
    cases h : m.e a with
    | none =>
      rw [sendEdge_none m hm a h, sendEdge_none n hn _ (by rw [r.property.e,h]; rfl)]
      rfl
    | some e =>
      rw [sendEdge_some m hm a e h, sendEdge_some n hn _ (r.j.e e) (by rw [r.property.e,h]; rfl)]
      exact congrArg some (r.links_link hm hn a e h)
  · funext x
    change (sendFace m x).bind _ = sendFace n (r.i.f x)
    cases h : m.f x with
    | none =>
      rw [sendFace_none m x h, sendFace_none n _ (by rw [r.property.f,h]; rfl)]
      rfl
    | some b =>
      rw [sendFace_some m x b h, sendFace_some n _ (r.j.f b) (by rw [r.property.f,h]; rfl)]
      rfl

/-- 構成16.5 の定数による持ち上げは制限と可換。 -/
theorem eta_restrict :
    eta n hn ≫ r.restrict hm hn = original r.j.map (r.j.compatible r.property.coarse) ≫ eta m hm := by
  rw [restrict_original, original_three, original_three, eta_three, eta_three,
    ← Three.map_comp, ← Three.map_comp,
    ← CellMap.shortMap_thenMap, ← CellMap.shortMap_thenMap]
  exact congrArg Three.map (Input.shortMap_congr ℚ (r.keep_project hm hn))

/-- 構成16.5 の成分の評価は制限と可換。 -/
theorem restrict_eps :
    r.restrict hm hn ≫ eps m hm = eps n hn ≫ original r.i.map (r.i.compatible r.property.fine) := by
  rw [restrict_original, original_three, original_three, eps_three, eps_three,
    ← Three.map_comp, ← Three.map_comp,
    ← CellMap.shortMap_thenMap, ← CellMap.shortMap_thenMap]
  exact congrArg Three.map (Input.shortMap_congr ℚ (r.factor_keep hm hn))

end Slice

end SHIGURE.Diagnostic.Image
