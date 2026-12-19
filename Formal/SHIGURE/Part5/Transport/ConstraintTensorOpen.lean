import Formal.SHIGURE.Part5.Transport.ConstraintTensorTrees

/-!
# 構成14.10c　全ての適用可能な解釈式の宣言制限と係数変更

## Implementation notes

規則を置き換えた開いた木の入力・出力に、第8章の式の健全性と各型の可換式を適用する。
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

/-- 設定14.9(4) を原始規則の解釈式で照合する。 -/
theorem tree_square (b : R →ₐ[k] S) (r : IndexedDiagramRule (input D).spec)
    (x : (data (input D) R).domain r) :
    OpenRuleEvaluates (R := data (input (smaller C)) S)
      (Γ := fun j => typeSelect C ((indexedDiagramRuleShape (input D).spec).inputType r j))
      (fun j => (change (input (smaller C)) b).onData _ (dataSelect C _ (x.val.2 j)))
      ((trees C S).rule r ((change (input D) b).onParameter r x.val.1))
      ((change (input (smaller C)) b).onData _
        (dataSelect C _ ((data (input D) R).interpret r x))) := by
  have e := trees_sound C r ((change (input D) b).onParameter r x.val.1)
    (fun j => (change (input D) b).onData _ (x.val.2 j)) ((change (input D) b).domain_mem r x)
  have h (j) := data_square C b _ (x.val.2 j)
  erw [← data_square C b _ ((data (input D) R).interpret r x),
    (change (input D) b).interpret_comm, ← funext h]
  exact e


end Tensor
end SHIGURE.Transport.Constraint
