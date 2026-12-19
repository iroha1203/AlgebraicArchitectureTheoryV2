import Formal.SHIGURE.Part5.Diagnostics.ImageSource
import Formal.SHIGURE.Part5.Diagnostics.ImageTarget

/-!
# 構成16.5　持ち上げ成分の総空間

## Implementation notes

係数の元を、粗セルとその上の連結成分の対を添字とする関数として扱う。頂点の等式は細頂点からの写像を経由して証明する。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の粗頂点とその上の成分の組。 -/
abbrev Verts := Σ c, Component (phi m hm c)

/-- 構成16.5 の粗辺とその上の成分の組。 -/
abbrev Links := Σ e, Component (gamma m hm e)

/-- 構成16.5 の粗面と持ち上げの組。 -/
abbrev Tiles := Σ b, Psi m b

/-- 構成16.5 の細頂点を成分で置き換える。 -/
def mark (v : K.V) : Verts m hm := ⟨m.v v,part _ ⟨v,rfl⟩⟩

/-- 構成16.5 の持ち上げの始点。 -/
def start (e : Links m hm) : Verts m hm := ⟨M.s e.1,src m hm e.1 e.2⟩

/-- 構成16.5 の持ち上げの終点。 -/
def finish (e : Links m hm) : Verts m hm := ⟨M.t e.1,tgt m hm e.1 e.2⟩

/-- 構成16.5 の粗頂点の表示を変えても細頂点の像は同じ。 -/
theorem mark_eq (v : K.V) {c : M.V} (h : m.v v = c) :
    mark m hm v = ⟨c, part (phi m hm c) ⟨v,h⟩⟩ := by
  subst c
  rfl

/-- 構成16.5 の持ち上げの代表を取る。 -/
def link (a : K.E) (e : M.E) (h : m.e a = some e) : Links m hm :=
  ⟨e,part _ ⟨a,h⟩⟩

/-- 構成16.5 の始点の計算。 -/
theorem start_link (a : K.E) (e : M.E) (h : m.e a = some e) :
    start m hm (link m hm a e h) = mark m hm (K.s a) :=
  (mark_eq m hm _ (hm.edge a e h).1).symm

/-- 構成16.5 の終点の計算。 -/
theorem finish_link (a : K.E) (e : M.E) (h : m.e a = some e) :
    finish m hm (link m hm a e h) = mark m hm (K.t a) :=
  (mark_eq m hm _ (hm.edge a e h).2).symm

end SHIGURE.Diagnostic.Image
