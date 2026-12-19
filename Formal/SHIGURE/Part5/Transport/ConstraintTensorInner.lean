import Formal.SHIGURE.Part5.Transport.ConstraintTensorDrop

/-!
# 構成14.10c　組み立ての途中の宣言制限

## Implementation notes

第8章の全ての中間値に関して、検査を外した表示上の宣言制限の像を一意に持ち上げる。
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
open Restriction
variable {P : PolynomialDiagramSpec k} (C : Selection P)

/-- 一つの許容候補を制限したときの多重線形性。 -/
theorem cut_tensor (x : CandidateDiagram (spec P) R) :
    IsTensor (Restriction.cut C (Tensor.forget x)).data := by
  rw [cut_data]
  exact rawCut_tensor C (forget_isTensor x)

/-- 中間値を制限した結果は全てテンソル表示に戻る。 -/
theorem inner_exists (t : DiagramRuleType P) (x : diagramRuleData (spec P) R t) :
    ∃ y : diagramRuleData (spec C.spec) R (typ C t),
      drop C.spec (typ C t) y = restrictData C t (drop P t x) := by
  classical
  cases t with
  | none =>
    exact ⟨pack (Restriction.cut C (Tensor.forget x)) (cut_tensor C x),rfl⟩
  | some i =>
    suffices h : ∃ j, typ C (some i) = some j by
      obtain ⟨j,e⟩ := h
      exact (show Function.Surjective (drop (R := R) C.spec (typ C (some i))) by
        rw [e]
        exact drop_surjective C.spec j) _
    rcases i with ⟨v,_ | s⟩ | _
    · exact ⟨_,rfl⟩
    · by_cases h : ambientSlotKept P C.names v s <;>
        simp only [typ, diagramContextRuleType, h, ↓reduceDIte] <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

/-- 添字を付ける前の全組立型の宣言制限。 -/
def inner (t : DiagramRuleType P) (x : diagramRuleData (spec P) R t) :
    diagramRuleData (spec C.spec) R (typ C t) :=
  (inner_exists C t x).choose

/-- 第8章で指定した制限との一致。 -/
theorem drop_inner (t : DiagramRuleType P) (x : diagramRuleData (spec P) R t) :
    drop C.spec (typ C t) (inner C t x) = restrictData C t (drop P t x) :=
  (inner_exists C t x).choose_spec

/-- 全組立型の宣言制限と係数変更の可換性。 -/
theorem inner_change (b : R →ₐ[k] S) (t : DiagramRuleType P) (x : diagramRuleData (spec P) R t) :
    inner C t (wholeDiagramCoefficientData (P := spec P) b t x) =
      wholeDiagramCoefficientData (P := spec C.spec) b (typ C t) (inner C t x) := by
  apply drop_injective C.spec
  rw [drop_inner, drop_change, drop_change, drop_inner, restrictData_change]


end Tensor
end SHIGURE.Transport.Constraint
