import Formal.SHIGURE.Part5.Diagnostics.ImageSquare

/-!
# 構成16.5　成分への制限

## Implementation notes

垂直辺と混在面を保つことを直接確認し、持ち上げの連結成分を送る写像を得る。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M K' M' : Cells.{u}} {m : CellMap K M} {n : CellMap K' M'}
namespace Slice
variable (r : Slice m n) (hm : m.Compatible) (hn : n.Compatible)

/-- 構成16.5 の Φ の成分の対応。垂直辺は元の比較でも垂直辺となる。 -/
def phiMap (c : M.V) : Component (phi m hm c) → Component (phi n hn (r.j.v c)) :=
  onComponent (phi m hm c) (fun x => part _ (r.vertex c x)) fun a => by
    let b : OverVertical n (r.j.v c) :=
      ⟨r.i.e a.val,by rw [r.e,a.property.1]; rfl,
        by rw [r.i.s,r.v,a.property.2]⟩
    exact (congrArg (part (phi n hn (r.j.v c))) (Subtype.ext (r.i.s a.val).symm)).trans
      ((part_edge (phi n hn (r.j.v c)) b).trans
        (congrArg (part (phi n hn (r.j.v c))) (Subtype.ext (r.i.t a.val))))

/-- 構成16.5 の混在面の正符号側の辺を保つ。 -/
theorem keep_other {e : M.E} (x : OverMixed m e) :
    (other n hn (r.mixed e x)).val = r.i.e (other m hm x).val := by
  rcases mixed_cases m hm x with ⟨h,_⟩ | ⟨h,_⟩
  · rw [other_left m hm x h, other_left]
    · exact r.i.last x.val
    · change n.e (K'.e01 (r.i.f x.val)) = none
      rw [r.i.first, r.e, h]; rfl
  · rw [other_right m hm x h, other_right]
    · exact r.i.first x.val
    · change n.e (K'.e01 (r.i.f x.val)) = some _
      rw [r.i.first, r.e, h]; rfl

/-- 構成16.5 の Γ の成分の対応。 -/
def gammaMap (e : M.E) : Component (gamma m hm e) → Component (gamma n hn (r.j.e e)) :=
  onComponent (gamma m hm e) (fun x => part _ (r.edge e x)) fun a => by
    exact (congrArg (part (gamma n hn (r.j.e e))) (Subtype.ext (r.i.second a.val).symm)).trans
      ((part_edge (gamma n hn (r.j.e e)) (r.mixed e a)).trans
        (congrArg (part (gamma n hn (r.j.e e))) (Subtype.ext (r.keep_other hm hn a))))

/-- 構成16.5 の Φ の成分の代表での式。 -/
theorem phiMap_part (c : M.V) (x : OverVertex m c) :
    r.phiMap hm hn c (part _ x) = part _ (r.vertex c x) := rfl

/-- 構成16.5 の Γ の成分の代表での式。 -/
theorem gammaMap_part (e : M.E) (x : OverEdge m e) :
    r.gammaMap hm hn e (part _ x) = part _ (r.edge e x) := rfl

end Slice

end SHIGURE.Diagnostic.Image
