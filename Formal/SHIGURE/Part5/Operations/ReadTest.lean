import Formal.SHIGURE.Part5.Operations.ReadInduced
import Formal.SHIGURE.Part5.Operations.GraphTest
import Formal.SHIGURE.Part5.Diagnostics.TriangleCohomology

/-!
# 構成16.12　三角形の指定障害と診断の検査

## Implementation notes

例16.14 の一辺の単位遷移を実際の係数から作り、誘導写像と構成16.2a の周期で検査する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit
open Triangle

/-- 例16.14 の一操作の三角形で用いる空関係。 -/
abbrev noneRelated : PUnit.{1} × PUnit.{1} → PUnit.{1} × PUnit.{1} → Prop := fun _ _ => False

/-- 例16.14 の一操作の空関係はラベルを保存する。 -/
theorem preserves : Preserves data noneRelated := fun _ _ h => h.elim

/-- 例16.14 の一操作の空関係は完全。 -/
theorem complete : Complete data noneRelated := by
  intro p q _
  rw [Subsingleton.elim p q]
  exact Relation.EqvGen.refl _

/-- 例16.14 の第一の遷移は辺 01 だけで一度作用する。 -/
def pulse (e : cells.E) : Moves noneRelated :=
  if (show Fin 3 from e) = 0 then step noneRelated ((),()) else 0

/-- 例16.14 の局所状態零での不一致は実際の遷移に一致する。 -/
theorem mismatch_zero (ξ : cells.E → Moves noneRelated) :
    mismatch cells noneRelated ξ 0 = ξ := by
  funext e
  simp [mismatch_coord]

/-- 例16.14 の単位遷移は構成16.2a の第一辺の値 1 に読まれる。 -/
theorem read_pulse (Λ : Type*) [CommRing Λ] :
    readEdge input preserves Λ pulse = first Λ 1 := by
  funext a e
  rw [readEdge_apply,first,pulse]
  split
  · have ha : a = Operation.label data ((),()) :=
      (label_eq a).trans (label_eq _).symm
    rw [readout_step,if_pos ha,Int.cast_one]
  · rw [map_zero,Pi.zero_apply,Int.cast_zero]

/-- 例16.14 の非零診断を構成16.12 の誘導写像で計算する。 -/
theorem induced_pulse :
    induced input preserves ℚ triangle_simple (obstruction cells noneRelated pulse 0) =
      toClass ℚ (first ℚ 1) := by
  rw [obstruction_eq_edgeClass,mismatch_zero,induced_apply,read_pulse]
  rfl

/-- 例16.14 の単位遷移の診断類は非零。 -/
theorem diag_pulse : diag input preserves ℚ triangle_simple pulse 0 ≠ 0 := by
  rw [diag_eq,induced_pulse]
  exact first_one_ne_zero ℚ

/-- 例16.14 の単位遷移の実際の障害も非零。 -/
theorem obstruction_pulse : obstruction cells noneRelated pulse 0 ≠ 0 := by
  intro he
  exact diag_pulse ((diag_eq input preserves ℚ triangle_simple pulse 0).trans
    (by rw [he,map_zero]))

/-- 構成16.12 の同じ三角形で零遷移なら任意の状態で診断類が消える。 -/
theorem diag_zero (p : cells.V → Moves noneRelated) :
    diag input preserves ℚ triangle_simple 0 p = 0 := by
  rw [diag_eq, ← zero_add p,obstruction_add,obstruction_eq_edgeClass,mismatch_zero]
  change induced _ _ _ _ (toEdgeClass cells noneRelated 0) = _
  rw [map_zero,map_zero]

end Circuit

end SHIGURE.Diagnostic.Operation
