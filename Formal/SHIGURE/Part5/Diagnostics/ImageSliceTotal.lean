import Formal.SHIGURE.Part5.Diagnostics.ImageSlice

/-!
# 構成16.5　持ち上げ成分の総空間の制限

## Implementation notes

成分の制限を粗セルと成分の組の上で記述し、代表から直接与えた像と等しいことを示す。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M K' M' : Cells.{u}} {m : CellMap K M} {n : CellMap K' M'}
namespace Slice
variable (r : Slice m n) (hm : m.Compatible) (hn : n.Compatible)

/-- 構成16.5 の頂点成分の制限。 -/
def vertices (v : Verts m hm) : Verts n hn :=
  ⟨r.j.v v.1,r.phiMap hm hn v.1 v.2⟩

/-- 構成16.5 の辺成分の制限。 -/
def links (a : Links m hm) : Links n hn :=
  ⟨r.j.e a.1,r.gammaMap hm hn a.1 a.2⟩

/-- 構成16.5 の面成分の制限。 -/
def tiles (f : Tiles m) : Tiles n := ⟨r.j.f f.1,r.face f.1 f.2⟩

/-- 構成16.5 の細頂点の像を制限と交換する。 -/
theorem vertices_mark (x : K.V) : r.vertices hm hn (mark m hm x) = mark n hn (r.i.v x) :=
  (mark_eq n hn _ (r.property.v x)).symm

/-- 構成16.5 で同じ細辺に付随する成分は粗辺の表示によらない。 -/
theorem link_eq {a b : K.E} {e d : M.E} (ha : m.e a = some e) (hb : m.e b = some d)
    (h : a = b) : link m hm a e ha = link m hm b d hb := by
  subst b
  cases Option.some.inj (ha.symm.trans hb)
  rfl

/-- 構成16.5 の持ち上げた辺の制限を代表で計算する。 -/
theorem links_link (a : K.E) (e : M.E) (h : m.e a = some e) :
    r.links hm hn (link m hm a e h) =
      link n hn (r.i.e a) (r.j.e e) (by rw [r.property.e,h]; rfl) := rfl

/-- 構成16.5 の始点成分の制限は端点を保つ。 -/
theorem links_start (x : Links m hm) :
    start n hn (r.links hm hn x) = r.vertices hm hn (start m hm x) := by
  obtain ⟨e,u⟩ := x
  obtain ⟨a,rfl⟩ := part_surjective (gamma m hm e) u
  change start _ _ (r.links hm hn (link m hm a.val e a.property)) =
    r.vertices hm hn (start m hm (link m hm a.val e a.property))
  rw [links_link, start_link, start_link, vertices_mark, r.property.fine.s]

/-- 構成16.5 の終点成分の制限は端点を保つ。 -/
theorem links_finish (x : Links m hm) :
    finish n hn (r.links hm hn x) = r.vertices hm hn (finish m hm x) := by
  obtain ⟨e,u⟩ := x
  obtain ⟨a,rfl⟩ := part_surjective (gamma m hm e) u
  change finish _ _ (r.links hm hn (link m hm a.val e a.property)) =
    r.vertices hm hn (finish m hm (link m hm a.val e a.property))
  rw [links_link, finish_link, finish_link, vertices_mark, r.property.fine.t]

/-- 構成16.5 の持ち上げた面の制限は辺 01 を保つ。 -/
theorem tiles_01 (x : Tiles m) :
    side01 n hn (r.tiles x) = r.links hm hn (side01 m hm x) := by
  rw [side01_link, side01_link, links_link]
  exact link_eq hn _ _ (r.property.fine.first x.2.val)

/-- 構成16.5 の持ち上げた面の制限は辺 02 を保つ。 -/
theorem tiles_02 (x : Tiles m) :
    side02 n hn (r.tiles x) = r.links hm hn (side02 m hm x) := by
  rw [side02_link, side02_link, links_link]
  exact link_eq hn _ _ (r.property.fine.second x.2.val)

/-- 構成16.5 の持ち上げた面の制限は辺 12 を保つ。 -/
theorem tiles_12 (x : Tiles m) :
    side12 n hn (r.tiles x) = r.links hm hn (side12 m hm x) := by
  rw [side12_link, side12_link, links_link]
  exact link_eq hn _ _ (r.property.fine.last x.2.val)

end Slice

end SHIGURE.Diagnostic.Image
