import Formal.SHIGURE.Part5.Diagnostics.ImageTotal
import Mathlib.Data.Finite.Sigma

/-!
# 構成16.5　順像係数に対応するセル系

## Implementation notes

粗面上の持ち上げを、実際に現れる三辺の成分に送る。端点の整合性を細側の三つの等式から得てセル系を作る。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の持ち上げた面の最初の辺。 -/
def side01 (f : Tiles m) : Links m hm :=
  link m hm _ _ (hm.face _ _ f.2.property).1

/-- 構成16.5 の持ち上げた面の負の符号の辺。 -/
def side02 (f : Tiles m) : Links m hm :=
  link m hm _ _ (hm.face _ _ f.2.property).2.1

/-- 構成16.5 の持ち上げた面の最後の辺。 -/
def side12 (f : Tiles m) : Links m hm :=
  link m hm _ _ (hm.face _ _ f.2.property).2.2

/-- 構成16.5 の係数射の第零頂点での整合。 -/
theorem v0 (f : Tiles m) :
    start m hm (side01 m hm f) = start m hm (side02 m hm f) := by
  rw [side01, side02, start_link, start_link, K.v0]

/-- 構成16.5 の係数射の第一頂点での整合。 -/
theorem v1 (f : Tiles m) :
    finish m hm (side01 m hm f) = start m hm (side12 m hm f) := by
  rw [side01, side12, finish_link, start_link, K.v1]

/-- 構成16.5 の係数射の第二頂点での整合。 -/
theorem v2 (f : Tiles m) :
    finish m hm (side02 m hm f) = finish m hm (side12 m hm f) := by
  rw [side02, side12, finish_link, finish_link, K.v2]

/-- 構成16.5 の順像係数複体を表示する有限セル系。 -/
def middle : Cells.{u} where
  V := Verts m hm
  E := Links m hm
  F := Tiles m
  s := start m hm
  t := finish m hm
  e01 := side01 m hm
  e02 := side02 m hm
  e12 := side12 m hm
  v0 := v0 m hm
  v1 := v1 m hm
  v2 := v2 m hm

/-- 構成16.5 の定数係数を持ち上げるための第一射影。 -/
def project : CellMap (middle m hm) M :=
  ⟨fun x => x.1, fun x => some x.1, fun x => some x.1⟩

/-- 構成16.5 の第一射影は命題16.2 の条件を満たし、退化を含まない。 -/
theorem project_compatible : (project m hm).Compatible where
  edge _ _ h := by cases h; exact ⟨rfl,rfl⟩
  collapse _ h := by cases h
  face _ _ h := by cases h; exact ⟨rfl,rfl,rfl⟩
  cancel _ h := by cases h

end SHIGURE.Diagnostic.Image
