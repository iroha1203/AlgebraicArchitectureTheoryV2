import Formal.SHIGURE.Part5.Diagnostics.AddCells
import Formal.SHIGURE.Part5.Diagnostics.CellExample

/-!
# 定理16.22　ループへの三角形追加の検査

## Implementation notes

辺の支持だけを空にすれば、新しい頂点と始点側の辺が見えても残りの新セルは見えない。頂点の支持の交差だけからは生成できない例を使う。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}}

open Example
namespace Addition

/-- 定理16.22 の一般支持の検査。頂点だけを可視にしたループ。 -/
def sparse : Support loop Unit where
  v _ := Set.univ
  e _ := ∅
  f _ := ∅

/-- 定理16.22 の検査例の元の支持は face 単調。 -/
theorem sparse_mono : sparse.FaceMono :=
  ⟨fun _ => Set.empty_subset _,fun _ => Set.empty_subset _,fun _ => Set.empty_subset _,
    fun _ => Set.empty_subset _,fun _ => Set.empty_subset _⟩

/-- 定理16.22 のループへの三角形追加で端点が一致しても新旧の名前は異なる。 -/
theorem loop_distinct :
    let K := cells (K := loop) ()
    K.e01 none ≠ K.e02 none ∧ K.e02 none ≠ K.e12 none ∧ K.e01 none ≠ K.e12 none :=
  by
    dsimp only
    refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h

/-- 定理16.22 の始点だけが見える場合。v' と c は見え、b と面は見えない。 -/
theorem sparse_pair :
    let W := support () sparse
    W.FaceMono ∧ () ∈ W.v none ∧ () ∈ W.e none ∧ () ∉ W.e (some none) ∧ () ∉ W.f none :=
  ⟨mono () sparse sparse_mono,Set.mem_univ _,Set.mem_univ _,id,id⟩

end Addition

end SHIGURE.Diagnostic.Deformation
