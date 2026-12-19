import Formal.SHIGURE.Part5.Transport.ConstraintTensorLabel

/-!
# 構成14.10c　多重線形性と固定の両立

## Implementation notes

比較行列と保持する名前の間の可換性を全代数上で比較する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Tensor

open Intertwining
variable (D : Input k) (x y : Raw D R) (f : Label (input D) R x.index y.index)

/-- 入力の全ベクトルに関する式は同じ。 -/
theorem source_iff :
    Pins f (input D).original.sharedSource ↔ Pins (labels D f) D.original.sharedSource := by
  constructor <;> intro h K _ _ v p <;> exact h K v p

/-- 出力の全ベクトルに関する式は同じ。 -/
theorem target_iff :
    Pins f (input D).original.sharedTarget ↔ Pins (labels D f) D.original.sharedTarget := by
  constructor <;> intro h K _ _ v p <;> exact h K v p

/-- 固定宣言の全ベクトルに関する式は同じ。 -/
theorem fixed_iff :
    Pins f (input D).original.fixed ↔ Pins (labels D f) D.original.fixed := by
  constructor <;> intro h K _ _ v p <;> exact h K v p


end Tensor
end SHIGURE.Transport.Constraint
