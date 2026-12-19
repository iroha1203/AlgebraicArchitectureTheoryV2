import Formal.SHIGURE.Part5.Transport.ConstraintTensorData

/-!
# 構成14.10c　全組立型を葉とする組の輸送

## Implementation notes

各葉の型に沿って宣言制限を施し、任意の深さの組について同じ係数変更の式を得る。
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
open Restriction (Plan smaller onWitness retype onWitness_square)
variable {D : Input k} (C : Plan D)

/-- 許容記録の witness を宣言制限してから係数を変えてもよい。 -/
theorem select_witness (b : R →ₐ[k] S) (w : Witness (indexedDiagramRuleShape (input D).spec))
    (x : w.Value (data (input D) R)) :
    onWitness (X := data (input D) S) (X' := data (input (smaller C)) S) (typeSelect C) (dataSelect C)
      w (w.map (change (input D) b) x) =
    (retype (B := indexedDiagramRuleShape (input (smaller C)).spec) (typeSelect C) w).map (change (input (smaller C)) b)
      (onWitness (X := data (input D) R) (X' := data (input (smaller C)) R) (typeSelect C) (dataSelect C) w x) :=
  onWitness_square _ _ _ _ _ (data_square C b) w x

/-- 未検査の記録を葉に含む場合の宣言制限と係数変更。 -/
theorem select_rawWitness (b : R →ₐ[k] S) (w : Witness (indexedDiagramRuleShape (input D).spec))
    (x : w.Value (rawData (input D) R)) :
    onWitness (X := rawData (input D) S) (X' := rawData (input (smaller C)) S) (typeSelect C) (rawDataSelect C)
      w (w.map (rawChange (input D) b) x) =
    (retype (B := indexedDiagramRuleShape (input (smaller C)).spec) (typeSelect C) w).map (rawChange (input (smaller C)) b)
      (onWitness (X := rawData (input D) R) (X' := rawData (input (smaller C)) R) (typeSelect C) (rawDataSelect C) w x) :=
  onWitness_square _ _ _ _ _ (rawData_square C b) w x



end Tensor
end SHIGURE.Transport.Constraint
