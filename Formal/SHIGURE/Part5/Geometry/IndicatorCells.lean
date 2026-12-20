import Formal.SHIGURE.Part5.Geometry.ScalarInput
import Mathlib.Algebra.Group.Fin.Basic

/-!
# 補題D.2　順序を固定した二次元骨格と閉路辺の支持

## Implementation notes

異なる順列を別のセルにしないよう、辺と面には真に増加する頂点列を使う。
閉路は最後の辺のみ頂点順と逆に進む。全支持を none で表し、各辺の Source は
進行方向の始点で区別する。辺と面の支持は定義16.1 の頂点支持の交差から生成する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ}

/-- 補題D.2 の零条件数 r に対する頂点数。非空性を型から読み取れる形にする。 -/
abbrev count (r : ℕ) := max 2 r + 1

/-- 補題D.2 の頂点数の式。空の零条件列でも三頂点を持つ。 -/
theorem count_eq (r : ℕ) : count r = max 3 (r + 1) := by
  unfold count
  omega

/-- 補題D.2 の頂点。巡回加算と頂点順の両方を使う。 -/
abbrev Vertex (r : ℕ) := Fin (count r)

/-- 補題D.2 の有向辺。 -/
abbrev Edge (r : ℕ) := {p : Vertex r × Vertex r // p.1 < p.2}

/-- 補題D.2 の面。 -/
abbrev Face (r : ℕ) :=
  {p : Vertex r × Vertex r × Vertex r // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

/-- 補題D.2 の単体の二次元骨格。辺の向きは頂点順に従う。 -/
def cells (r : ℕ) : Cells where
  V := Vertex r
  E := Edge r
  F := Face r
  s e := e.val.1
  t e := e.val.2
  e01 f := ⟨(f.val.1, f.val.2.1), f.property.1⟩
  e02 f := ⟨(f.val.1, f.val.2.2), f.property.1.trans f.property.2⟩
  e12 f := ⟨(f.val.2.1, f.val.2.2), f.property.2⟩
  v0 _ := rfl
  v1 _ := rfl
  v2 _ := rfl

/-- 補題D.2 の閉路の各辺の Source と全支持 Source。 -/
abbrev Source (r : ℕ) := Option (Vertex r)

/-- 補題D.2 の頂点支持。各閉路辺の両端と全支持を区別する。 -/
def atVertex (v : Vertex r) : Set (Source r) :=
  {s | ∀ i, s = some i → i = v ∨ i + 1 = v}

/-- 補題D.2 の閉路辺の Source の支持。 -/
theorem some_mem (i v : Vertex r) :
    some i ∈ atVertex v ↔ i = v ∨ i + 1 = v := by
  simp [atVertex]

/-- 補題D.2 の全支持 Source はどの頂点にも属する。 -/
theorem none_mem (v : Vertex r) : none ∈ atVertex v := by simp [atVertex]

/-- 補題D.2 の面にも頂点から支持を生成した実際のセル系。 -/
abbrev support (r : ℕ) := Support.generated (cells r) (atVertex (r := r))

/-- 補題D.2 の構成16.8 への入力条件。 -/
theorem mono (r : ℕ) : (support r).FaceMono := Support.generated_mono _

end SHIGURE.Diagnostic.Indicator
