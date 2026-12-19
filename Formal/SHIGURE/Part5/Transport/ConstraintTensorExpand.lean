import Formal.SHIGURE.Part5.Transport.ConstraintTensorNormal

/-!
# 構成14.10c　規則の全型における正規形の展開

## Implementation notes

多項式表示の添字付けの根だけを展開すると、同じ規則を生記録を出力する文法で評価できる。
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

/-- 完成した候補を生の配列に展開する置換の全型での作用。 -/
def expose : (t : IndexedDiagramRuleType D.spec) → (data D R).Data t → (rawData D R).Data t
  | none,x => ((normal D R).symm x).val
  | some _,x => x

/-- 原始記号と位置を保って、出力のみを生記録にした文法へ移る。 -/
def exposeTrees (R : Type u) [CommRing R] [Algebra k R] :
    RuleExpressionSubstitution (data D R) (rawData D R) where
  onType := id
  rule r p := OpenRuleExpr.app (R := rawData D R) r p (fun j => .var j)

/-- 出力型はどの規則の入力にもならず、出力だけを展開すればよい。 -/
theorem expose_sound :
    RuleExpressionSubstitutionSound (exposeTrees D R) (expose D) := by
  intro r p x d
  rcases r with ⟨i,r⟩ | i
  · exact OpenRuleEvaluates.app (R := rawData D R) (.inl ⟨i,r⟩) p
      (fun j => .var j) x (fun j => .var j) d
  · exact OpenRuleEvaluates.app (R := rawData D R) (.inr i) p
      (fun j => .var j) x (fun j => .var j) d


end Tensor
end SHIGURE.Transport.Constraint
