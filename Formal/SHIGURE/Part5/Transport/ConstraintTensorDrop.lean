import Formal.SHIGURE.Part5.Transport.ConstraintTensorCut
import Formal.SHIGURE.Part5.Transport.RestrictionWitness

/-!
# 構成14.10c　組み立ての途中の全型から多重線形性の検査を忘れる写像

## Implementation notes

一つの図式を組み立てる型だけに多重線形条件が加わる。頂点の操作の組、算術座標、スカラーの型は変えない。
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
variable (P : PolynomialDiagramSpec k)

/-- 添字を付ける前の組立途中の値から、多重線形性の検査を忘れる。 -/
def drop : (t : DiagramRuleType P) → diagramRuleData (spec P) R t → diagramRuleData P R t
  | none, x => Tensor.forget x
  | some (.inl ⟨_,_⟩), x => x
  | some (.inr _), x => x

/-- 組み立てた候補の全ての記録を回収する。 -/
theorem drop_injective (t : DiagramRuleType P) :
    Function.Injective (drop (R := R) P t) := by
  rcases t with _ | (⟨v,s⟩ | i)
  · intro x y h
    apply (candidateEquiv P R).injective
    exact Subtype.ext h
  · exact fun _ _ h => h
  · exact fun _ _ h => h

/-- 組み立てた候補以外では全ての値を取る。 -/
theorem drop_surjective (t : DiagramLeafType P) :
    Function.Surjective (drop (R := R) P (some t)) := by
  rcases t with ⟨v,s⟩ | i <;> exact fun x => ⟨x,rfl⟩

/-- 第8章の各型の係数変更は追加の検査に依存しない。 -/
theorem drop_change (b : R →ₐ[k] S) (t : DiagramRuleType P) (x : diagramRuleData (spec P) R t) :
    drop P t (wholeDiagramCoefficientData (P := spec P) b t x) =
      wholeDiagramCoefficientData (P := P) b t (drop P t x) := by
  rcases t with _ | (⟨v,_ | s⟩ | _) <;> rfl


end Tensor
end SHIGURE.Transport.Constraint
