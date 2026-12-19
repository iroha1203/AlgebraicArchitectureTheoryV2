import Formal.SHIGURE.Part5.Operations.Cover
import Formal.SHIGURE.Part5.Operations.GraphTest

/-!
# 構成16.12　三角形の交差とループでの失敗

## Implementation notes

構成16.12 で要求する単純性により、二重交差は辺一点となる。定義16.1 のループの端点では頂点が残る。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation

/-- 例16.14 の三角形の二重交差はその辺である。 -/
theorem triangle_inter :
    star Triangle.cells (2 : Fin 3) ∩ star Triangle.cells (0 : Fin 3) =
      {Sum.inr (2 : Fin 3)} :=
  star_inter _ triangle_simple (2 : Fin 3)

/-- 定義16.1 のループでは構成16.12 の端点間の交差の式が成立しない。 -/
theorem loop_inter :
    star Example.loop () ∩ star Example.loop () ≠ {Sum.inr ()} := by
  intro h
  have hx : Sum.inl () ∈ star Example.loop () ∩ star Example.loop () := ⟨rfl,rfl⟩
  rw [h] at hx
  cases hx

end SHIGURE.Diagnostic.Operation
