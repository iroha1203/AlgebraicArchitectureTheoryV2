import Formal.SHIGURE.Part5.Transport.ConstraintTensorInput

/-!
# 構成14.10c　有限自由テンソル記録の比較

## Implementation notes

禁止した係数の消滅を忘れると、同じ翻訳と比較行列を持つ多項式記録が得られる。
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
variable [Algebra k R] [Algebra k S] [Algebra k U]
variable (D : Input k)

/-- 多重線形性を表す追加式だけを忘れ、逆元と全ての行列を残す。 -/
def underlying (x : Record (input D) R) : Record D R :=
  (⟨x.1,forget (P := D.spec x.1) x.2⟩ : IndexedDiagramCandidate D.spec R)

/-- 制限された全ての正規形で禁止座標の消滅が成り立つ。 -/
theorem underlying_tensor (x : Record (input D) R) :
    IsTensor (underlying D x).2.data := forget_isTensor (P := D.spec x.1) x.2

/-- 元の正規形で多重線形性を確かめれば追加式を課せる。 -/
def lift (x : Record D R) (h : IsTensor x.2.data) : Record (input D) R :=
  (⟨x.1,pack x.2 h⟩ : IndexedDiagramCandidate (input D).spec R)

/-- 多重線形な記録は係数を変えずに往復する。 -/
theorem underlying_lift (x : Record D R) (h : IsTensor x.2.data) :
    underlying D (lift D x h) = x := rfl

/-- 追加方程式を戻せば逆元欄も含めて元通りになる。 -/
theorem lift_underlying (x : Record (input D) R) :
    lift D (underlying D x) (underlying_tensor D x) = x := rfl


/-- 元の記録に戻しても禁止座標に関する検査がそのまま成り立つ。 -/
theorem wrap_underlying (x : Record (input D) R) :
    wrap D ((normal D R).symm (underlying D x)).val =
      ((normal (input D) R).symm x).val := rfl

end Tensor
end SHIGURE.Transport.Constraint
