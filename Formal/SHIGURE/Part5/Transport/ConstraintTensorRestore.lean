import Formal.SHIGURE.Part5.Transport.ConstraintTensorAssemblyLift

/-!
# 構成14.10c　多重線形条件を検査する組立規則への引き戻し

## Implementation notes

開いた木の原始記号と入力位置を保つ。一般の多項式の組立結果には新たな検査があるため、ここでは式だけを移す。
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
variable (P : PolynomialDiagramSpec k)

/-- 位置は変えずに、その型の等式を明示して変数を用いる。 -/
def takeVar {A : RuleShape.{u}} (X : RuleData.{u,u} A) {n : ℕ}
    {Γ : Fin n → A.TypeName} (i : Fin n) {t : A.TypeName} (h : Γ i = t) :
    OpenRuleExpr X Γ t := by
  subst t
  exact .var i

/-- 型を揃えた変数の値は同じ位置から得る。 -/
theorem takeVar_eval {A : RuleShape.{u}} (X : RuleData.{u,u} A) {n : ℕ}
    {Γ : Fin n → A.TypeName} (i : Fin n) {t : A.TypeName} (h : Γ i = t)
    (x : (j : Fin n) → X.Data (Γ j)) :
    OpenRuleEvaluates x (takeVar X i h) (cast (congrArg X.Data h) (x i)) := by
  subst t
  exact .var i

/-- 多重線形な場合に使う組立規則への構文的置換。 -/
def restore (R : Type u) [CommRing R] [Algebra k R] :
    RuleExpressionSubstitution (wholeDiagramRules P R) (wholeDiagramRules (spec P) R) where
  onType := id
  rule
    | .vertex v a, p => OpenRuleExpr.app (R := wholeDiagramRules (spec P) R) (DiagramRule.vertex v a) p (fun j => .var j)
    | .scalar, p => OpenRuleExpr.app (R := wholeDiagramRules (spec P) R) DiagramRule.scalar p (fun j => Fin.elim0 j)
    | .assemble, p => OpenRuleExpr.app (R := wholeDiagramRules (spec P) R) DiagramRule.assemble p (fun j => takeVar _ j
        (assembly_type P ((diagramAssemblyEnumeration P).symm j)).symm)

/-- どの原始規則も、最終候補を部分式から受け取ることはない。 -/
theorem leaf_input (r : DiagramRule P) (i : Fin ((diagramRuleShape P).arity r)) :
    ∃ s : DiagramLeafType P, (diagramRuleShape P).inputType r i = some s := by
  cases r with
  | vertex => exact ⟨_,rfl⟩
  | scalar => exact Fin.elim0 i
  | assemble =>
    change ∃ s, diagramAssemblyType P ((diagramAssemblyEnumeration P).symm i) = some s
    cases (diagramAssemblyEnumeration P).symm i <;> exact ⟨_,rfl⟩


end Tensor
end SHIGURE.Transport.Constraint
