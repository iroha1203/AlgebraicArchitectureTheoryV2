import Formal.SHIGURE.Part5.Transport.ConstraintTensorSubstitution
import Formal.SHIGURE.Part5.Transport.ConstraintTensorData

/-!
# 構成14.10c　翻訳添字を保持した規則置換

## Implementation notes

開いた木を翻訳添字ごとに移し、最後にその添字を付ける。全型での宣言制限のうち出力が関手の対象作用と一致することも照合する。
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
open Restriction (Plan smaller)
variable {D : Input k} (C : Plan D)

/-- 元の規則木の宣言制限を、翻訳添字付きのテンソル記録に移す。 -/
def trees (R : Type u) [CommRing R] [Algebra k R] :
    RuleExpressionSubstitution (data (input D) R) (data (input (smaller C)) R) :=
  indexedDiagramSubstitutionLift (input D).spec (input (smaller C)).spec R
    (fun i => innerTrees (C.atIndex i) R) (fun _ => rfl)

/-- 組立後の制限は同じ候補の制限である。 -/
theorem inner_candidate {P : PolynomialDiagramSpec k} (A : Restriction.Selection P)
    (x : CandidateDiagram (spec P) R) :
    Tensor.forget (P := A.spec) (inner A none x) = Restriction.cut A (Tensor.forget x) :=
  drop_inner A none x

/-- 全ての型で実際の置換に付随する値写像になる。 -/
theorem trees_data :
    indexedDiagramSubstitutionLiftData (input D).spec (input (smaller C)).spec R
      (fun i => innerTrees (C.atIndex i) R) (fun _ => rfl)
      (fun i => inner (C.atIndex i)) = Tensor.dataSelect (R := R) C := by
  funext t x
  rcases t with _ | ⟨i,t⟩
  · apply underlying_injective (smaller C)
    change (⟨x.1,Tensor.forget (P := (C.atIndex x.1).spec) (inner (C.atIndex x.1) none x.2)⟩ :
      IndexedDiagramCandidate (smaller C).spec R) =
      (Restriction.select C R).obj (underlying D x)
    rw [inner_candidate, Restriction.select_obj]
    rfl
  rfl

/-- 包含した添字の根も含め、適用域上で規則の値と開いた木の値が一致する。 -/
theorem trees_sound : RuleExpressionSubstitutionSound (trees C R) (Tensor.dataSelect C) := by
  have e := indexedDiagramSubstitutionLift_sound (input D).spec (input (smaller C)).spec R
    (fun i => innerTrees (C.atIndex i) R) (fun _ => rfl)
    (fun i => inner (C.atIndex i)) (fun i => inner_sound (C.atIndex i))
  rw [trees_data] at e
  exact e


end Tensor
end SHIGURE.Transport.Constraint
