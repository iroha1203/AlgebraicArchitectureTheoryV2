import Formal.SHIGURE.Part5.Transport.ConstraintTensorTest
import Formal.SHIGURE.Part5.Transport.ConstraintTensorForget
import Formal.SHIGURE.Part5.Transport.ConstraintSelect

/-!
# 構成14.10c　テンソル条件を課した実際の規則と係数の像

## Implementation notes

一次と二次の量を元の定義8.5の判定に通し、追加の検査が二次だけを除くことを示す。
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
open GeneralQuadraticExamples WholeDiagramNormalFormExamples ActualModelExamples BoundedPrimitiveBasicExamples
namespace Example

/-- 既存の一つの翻訳で一次と二次の量を記録する。 -/
def row (n : ℕ) (h : n ≤ 2) : Record (single bare) ℤ :=
  (⟨⟨PUnit.unit⟩,candidate n h⟩ : IndexedDiagramCandidate (single bare).spec ℤ)

/-- 一次の量を含む許容記録。 -/
def actual : Admitted (input (single bare)) ℤ :=
  ⟨lift (single bare) (row 1 (by decide)) linear, checked _ _⟩

/-- 同じ生記録の追加検査で二次の量を除く。 -/
theorem fails :
    ¬ valid (input (single bare))
      (wrap (single bare) ((normal (single bare) ℤ).symm (row 2 le_rfl)).val) := by
  intro h
  exact quadratic ((valid_iff (single bare) _).mp h).2

/-- 設定14.9(1) の許容記録関手の像に元の多重線形性が実際に備わる。 -/
theorem image {S : Type} [CommRing S] [Algebra ℤ S] (b : ℤ →ₐ[ℤ] S) :
    IsTensor (underlying (single bare)
      ((Constraint.forget (input (single bare)) S).obj
        ((reading (input (single bare)) b).admitted.obj actual))).2.data :=
  underlying_tensor (single bare) _

end Example

end Tensor
end SHIGURE.Transport.Constraint
