import Formal.SHIGURE.Part5.Diagnostics.ImageSlicePull

/-!
# 構成16.5　順像係数複体の制限

## Implementation notes

成分制限を総空間のセル対応にまとめる。各次数の射は五つの係数射との可換性で使った成分ごとの制限そのものである。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M K' M' : Cells.{u}} {m : CellMap K M} {n : CellMap K' M'}

/-- 構成16.5 の出現を保つ制限を命題16.2 のセル対応として読む。 -/
def Keep.map (k : Keep K M) : CellMap K M := ⟨k.v,some ∘ k.e,some ∘ k.f⟩

/-- 構成16.5 の出現を保つ制限は命題16.2 の辺・面の条件を満たす。 -/
theorem Keep.compatible (k : Keep K M) : k.map.Compatible where
  edge a _ h := by cases h; exact ⟨(k.s a).symm,(k.t a).symm⟩
  collapse _ h := by cases h
  face x _ h := by
    cases h
    exact ⟨congrArg some (k.first x).symm,congrArg some (k.second x).symm,
      congrArg some (k.last x).symm⟩
  cancel _ h := by cases h

namespace Slice
variable (r : Slice m n) (hm : m.Compatible) (hn : n.Compatible)

/-- 構成16.5 の持ち上げの成分の対応をまとめたセル制限。 -/
def keep : Keep (middle m hm) (middle n hn) where
  v := r.vertices hm hn
  e := r.links hm hn
  f := r.tiles
  s := r.links_start hm hn
  t := r.links_finish hm hn
  first := r.tiles_01 hm hn
  second := r.tiles_02 hm hn
  last := r.tiles_12 hm hn

/-- 構成16.5 の順像係数複体の制限射。 -/
def restrict : direct n hn ⟶ direct m hm :=
  original (r.keep hm hn).map (r.keep hm hn).compatible

/-- 構成16.5 の制限は頂点ごとに Φ の成分で評価する。 -/
theorem restrict_zero (x : Verts n hn → ℚ) (c : M.V) :
    equiv0 m hm ((r.restrict hm hn).f 0 x) c =
      r.res0 hm hn c (equiv0 n hn x (r.j.v c)) :=
  funext fun u => (r.keep hm hn).map.shortMap_τ₁_apply ℚ (r.keep hm hn).compatible x ⟨c,u⟩

/-- 構成16.5 の制限は粗辺ごとに Γ の成分で評価する。 -/
theorem restrict_one (x : Links n hn → ℚ) (e : M.E) :
    equiv1 m hm ((r.restrict hm hn).f 1 x) e =
      r.res1 hm hn e (equiv1 n hn x (r.j.e e)) :=
  funext fun u => (r.keep hm hn).map.shortMap_τ₂_apply ℚ (r.keep hm hn).compatible x ⟨e,u⟩

/-- 構成16.5 の制限は粗面ごとに Ψ の成分で評価する。 -/
theorem restrict_two (x : Tiles n → ℚ) (b : M.F) :
    equiv2 m ((r.restrict hm hn).f 2 x) b =
      r.res2 b (equiv2 n x (r.j.f b)) :=
  funext fun u => (r.keep hm hn).map.shortMap_τ₃_apply ℚ (r.keep hm hn).compatible x ⟨b,u⟩

end Slice

end SHIGURE.Diagnostic.Image
