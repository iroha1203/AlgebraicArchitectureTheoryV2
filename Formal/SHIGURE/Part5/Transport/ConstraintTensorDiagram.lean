import Formal.SHIGURE.Part5.Transport.ConstraintTensorFull
import Formal.SHIGURE.Part5.Transport.ConstraintSelect

/-!
# 構成14.10c　テンソル記録の実行図式

## Implementation notes

共通の図式形に沿う移送を取り除くと、テンソル条件の検査前後で
第8章の頂点と生成辺が一致し、関係で割った後の実行図式も一致する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
open SHIGURE.SemanticChanges.CompletionCandidates

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- 翻訳ごとの追加方程式は同じ実行圏上の関手を変えない。 -/
theorem run_forget (P : PolynomialDiagramSpec k) (G : FiniteDiagramPresentation.{u})
    (h : P.shape = G) (x : CandidateDiagram (spec P) R) :
    run (spec P) G h x.toSemantic = run P G h (forget x).toSemantic := by
  subst G
  rfl

/-- テンソル記録を多項式記録と見ても、固定部分を選ぶ前の図式全体が一致する。 -/
theorem diagram_underlying (D : Input k) (x : Record (input D) R) :
    diagram (input D) ((realize (input D) R).obj x) =
      diagram D ((realize D R).obj (Tensor.underlying D x)) :=
  run_forget (D.spec x.1) D.shape (D.same x.1) x.2

end SHIGURE.Transport.Constraint.Tensor
