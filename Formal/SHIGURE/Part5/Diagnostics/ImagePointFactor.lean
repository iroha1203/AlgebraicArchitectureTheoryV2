import Formal.SHIGURE.Part5.Diagnostics.ImagePointFiber
import Formal.SHIGURE.Part5.Diagnostics.ImageFactor

/-!
# 構成16.5　一点上の成分への分解

## Implementation notes

例16.7 と恒等対応で同じ細辺を調べる。混在面を持つ場合の一般の整合性を示す前に、実際の比較の入力を作る。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 例16.7 の中間セル系には辺がない。 -/
theorem no_links (a : (middle collapse compatible).E) : False := a.1.elim

/-- 例16.7 の中間セル系には面がない。 -/
theorem no_tiles (a : (middle collapse compatible).F) : False := a.1.elim

/-- 例16.7 の中間セル系の頂点は一つ。 -/
theorem one_vertex (v : (middle collapse compatible).V) :
    v = (⟨(),center⟩ : Verts collapse compatible) := by
  rcases v with ⟨⟨⟩,w⟩
  exact congrArg (Sigma.mk ()) (fiber_connected w)

/-- 例16.7 の成分による分解が実際に命題16.2 の辺・面条件を満たす。 -/
theorem factor_ok : (factor collapse compatible).Compatible where
  edge _ e _ := (no_links e).elim
  collapse _ _ := (one_vertex _).trans (one_vertex _).symm
  face f := f.elim
  cancel f := f.elim

/-- 例16.7 の退化辺と恒等比較における非退化辺の対照。 -/
theorem factor_edges (a : Triangle.cells.E) :
    (factor collapse compatible).e a = none ∧
    (factor (CellMap.identity Triangle.cells) (CellMap.compatible_identity _)).e a ≠ none :=
  ⟨rfl, by exact Option.some_ne_none _⟩

/-- 例16.7 の成分側の複体からの射は命題16.2 の双対化で得られる。 -/
def epsilon := (factor collapse compatible).shortMap ℚ factor_ok

end Point

end SHIGURE.Diagnostic.Image
