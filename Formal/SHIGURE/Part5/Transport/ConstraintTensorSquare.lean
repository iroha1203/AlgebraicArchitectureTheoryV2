import Formal.SHIGURE.Part5.Transport.ConstraintTensorFull

/-!
# 構成14.10c　埋め込みと係数変更

## Implementation notes

禁止座標の検査を忘れる前後の係数変更を、記録と比較の両方で照合する。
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
variable (D : Input k) (b : R →ₐ[k] S)

/-- 生の全成分は同じ係数写像に従う。 -/
theorem underlying_change (x : Record (input D) R) :
    underlying D ((send (input D) b).obj x) = (send D b).obj (underlying D x) := rfl

/-- 追加検査を忘れる関手と係数変更は全比較についても可換である。 -/
theorem inclusion_change :
    send (input D) b ⋙ inclusion D S = inclusion D R ⋙ send D b := by
  refine Functor.hext (underlying_change D b) ?_
  intro x y f
  have e := forget_label D ((comparisons (input D) b).send f)
  have h := normalLabel_change D b (forgetHom D f)
  rw [normalLabel_change, labels_map] at e
  rw [forget_label] at h
  exact heq_of_eq (normalLabel_injective D (e.trans h.symm))

/-- 追加検査の証明は記録を増やさない。 -/
theorem underlying_injective : Function.Injective (underlying D (R := R)) := by
  intro x y h
  have e : ∀ z : Record D R, ∀ p : IsTensor z.2.data,
      ∀ w : Record D R, ∀ q : IsTensor w.2.data, z = w → lift D z p = lift D w q := by
    rintro z p _ q rfl
    rfl
  exact e _ (underlying_tensor D x) _ (underlying_tensor D y) h


end Tensor
end SHIGURE.Transport.Constraint
