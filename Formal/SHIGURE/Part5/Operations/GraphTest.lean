import Formal.SHIGURE.Part5.Operations.Graph
import Formal.SHIGURE.Part5.Operations.PrimitiveTest
import Formal.SHIGURE.Part5.Diagnostics.CellExample

/-!
# 構成16.12　三角形の単純性

## Implementation notes

無面三角形の向き 01、12、20 を使い、無向辺の重複を調べる。同じ定義16.1 のループを対照にする。
-/

open SimpleGraph
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Operation

/-- 例16.14 の三角形は単純グラフの条件を満たす。 -/
theorem triangle_simple : Simple Triangle.cells where
  noFace := inferInstanceAs (IsEmpty Empty)
  distinct := by
    change ∀ i : Fin 3, i ≠ i + 1
    decide
  unique := by
    intro e f
    change Fin 3 at e f
    change s(e,e + 1) = s(f,f + 1) → e = f
    rw [Sym2.eq_iff]
    fin_cases e <;> fin_cases f <;> decide

/-- 例16.14 の有向辺 20 も無向グラフに含まれる。 -/
theorem triangle_last : (graph Triangle.cells).Adj (2 : Fin 3) (0 : Fin 3) :=
  adjacent Triangle.cells triangle_simple (2 : Fin 3)

/-- 定義16.1 のループ例は構成16.12 の対象外。 -/
theorem loop_not_simple : ¬ Simple Example.loop :=
  fun h => h.distinct () rfl

end SHIGURE.Diagnostic.Operation
