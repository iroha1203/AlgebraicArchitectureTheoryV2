import Formal.SHIGURE.Part5.Diagnostics.DeformLaw
import Formal.SHIGURE.Part5.Diagnostics.DeformSeries
import Formal.SHIGURE.Part5.Diagnostics.DeformBasicTest
import Formal.SHIGURE.Part5.Diagnostics.LawApplication

/-!
# 定理16.22　実際の二被覆を使う細分と変形の列

## Implementation notes

命題16.2 にも使用した第3章の被覆を、粗い一値から二つの Source に細分してから辺分割する。領域の非空性が列の両側で一致するため、空領域への取り替えを検出できる。
-/

universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

open Example

/-- 定理16.22 の三重出現を分割して復元する有限列。 -/
def loopSeries : Series.{0,0,0} supported (Division.pattern () supported).oldSupport :=
  .cons loopStep (.cons loopJoin (.nil _))

/-- 定理16.22 の列の各段階で face 単調性が維持されることの検査。 -/
theorem impossible_series : IsEmpty (Series.{0,0,0} supported unsupported) :=
  ⟨fun d => unsupported_fails (d.mono supported_mono)⟩

namespace Sample
open CoverExample

/-- 定理16.22 の二被覆からの定義16.1 の入力。 -/
def start : Stage.{0,0} data := ⟨diagram.cells,Unit,input,Set.univ⟩

/-- 定理16.22 の細分。二つの Source を別々に読む。 -/
def fine := start.finer id Function.surjective_id CoverExample.q rfl

/-- 定理16.22 の細分後の可視ループを分割し、一面内の三重出現を含む全4出現を再三角形化する。 -/
def split : Basic.{0,0,0} fine.P.support
    (Division.support (false,false) fine.P.support) := .divide _ _

/-- 定理16.22 の実際の reading の変更から辺分割に進む列。 -/
def route : Route.{0,0,0} start (fine.move split) :=
  .refine id Function.surjective_id CoverExample.q rfl (.move split (.nil _))

/-- 定理16.22 の実際の被覆のラベルに関する全次数の同型。 -/
def iso (n : ℤ) := route.lawIso ℤ label n

/-- 定理16.22 の正しい逆像による列では、同じ入力の空領域には到達できない。 -/
theorem no_empty : IsEmpty (Route.{0,0,0} start {start with A := ∅}) :=
  ⟨fun d => Set.not_nonempty_empty (d.nonempty_iff.mp ⟨(),Set.mem_univ _⟩)⟩

end Sample

end SHIGURE.Diagnostic.Deformation
