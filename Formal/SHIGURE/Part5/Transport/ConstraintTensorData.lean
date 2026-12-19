import Formal.SHIGURE.Part5.Transport.ConstraintTensorSubstitution
import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelectSquare

/-!
# 構成14.10c　添字を付ける前後の全型の係数正方形

## Implementation notes

出力に許容条件を課す場合は比較ごと制限し、生記録の場合は検査前の全成分を制限する。組立途中の位置ではいずれも同じ宣言制限を用いる。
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
variable {D : Input k} (C : Plan D)

/-- 元の宣言選択によるテンソル版の型の写像。 -/
def typeSelect : IndexedDiagramRuleType (input D).spec →
    IndexedDiagramRuleType (input (smaller C)).spec :=
  (indexedDiagramSubstitutionLift (input D).spec (input (smaller C)).spec k
    (fun i => innerTrees (C.atIndex i) k) (fun _ => rfl)).onType

/-- 出力が許容候補の場合の型ごとの制限。 -/
def dataSelect : (t : IndexedDiagramRuleType (input D).spec) →
    (data (input D) R).Data t → (data (input (smaller C)) R).Data (Tensor.typeSelect C t)
  | none,x => (Tensor.select C R).obj x
  | some ⟨i,t⟩,x => inner (C.atIndex i) t x

/-- 全型について宣言制限と係数変更が可換である。 -/
theorem data_square (b : R →ₐ[k] S) (t : IndexedDiagramRuleType (input D).spec)
    (x : (data (input D) R).Data t) :
    Tensor.dataSelect C t ((change (input D) b).onData t x) =
      (change (input (smaller C)) b).onData (Tensor.typeSelect C t) (Tensor.dataSelect C t x) := by
  rcases t with _ | ⟨i,t⟩
  · exact CategoryTheory.Functor.congr_obj (Tensor.select_square C b) x
  exact inner_change (C.atIndex i) b t x

/-- 出力が生記録の場合の型ごとの制限。 -/
def rawDataSelect : (t : IndexedDiagramRuleType (input D).spec) →
    (rawData (input D) R).Data t → (rawData (input (smaller C)) R).Data (Tensor.typeSelect C t)
  | none,x => Tensor.rawSelect C x
  | some ⟨i,t⟩,x => inner (C.atIndex i) t x

/-- 未検査の出力と全ての組立型で成立する係数正方形。 -/
theorem rawData_square (b : R →ₐ[k] S) (t : IndexedDiagramRuleType (input D).spec)
    (x : (rawData (input D) R).Data t) :
    Tensor.rawDataSelect C t ((rawChange (input D) b).onData t x) =
      (rawChange (input (smaller C)) b).onData (Tensor.typeSelect C t) (Tensor.rawDataSelect C t x) := by
  rcases t with _ | ⟨i,t⟩
  · exact Tensor.rawSelect_change C b x
  exact inner_change (C.atIndex i) b t x


end Tensor
end SHIGURE.Transport.Constraint
