import Formal.SHIGURE.Part5.Transport.ConstraintTensorTranslate
import Formal.SHIGURE.Part5.Transport.ConstraintTensorInner

/-!
# 構成14.10c　支持された宣言制限の開いた置換

## Implementation notes

入力のパラメータと位置を保持して第8章の置換木を使用する。出力の多重線形条件が残るため、追加条件付きの文法でも定義域と値を復元できる。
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

/-- 元の宣言制限が与える開いた式への置換。 -/
abbrev baseTrees (R : Type u) [CommRing R] [Algebra k R] :=
  diagramContextSubstitution (R := R) P C.names C.trees C.closed C.sorts C.totals C.quantities
    C.extra C.units

/-- 規則記号の対応を通じて、同じ入力位置を持つ第8章の木をテンソル版に移す。 -/
def innerTrees (R : Type u) [CommRing R] [Algebra k R] :
    RuleExpressionSubstitution (wholeDiagramRules (spec P) R)
      (wholeDiagramRules (spec C.spec) R) :=
  (restore C.spec R).comp ((baseTrees C R).comp (erase P R))

/-- テンソル版の開いた解釈式は、全ての適用可能な入力で制限した値を返す。 -/
theorem inner_sound :
    RuleExpressionSubstitutionSound (innerTrees C R) (inner C) := by
  intro r p x d
  let F := (baseTrees C R).comp (erase P R)
  have h := RuleExpressionSubstitution.comp_sound (baseTrees C R) (erase P R)
    (drop P) (restrictData C) (erase_sound P R)
    (diagramContextSubstitution_sound (R := R) P C.names C.trees C.closed C.sorts C.totals
      C.quantities C.extra C.units) r p x d
  let Γ := fun j => F.onType ((diagramRuleShape (spec P)).inputType r j)
  let z := fun j => inner C _ (x j)
  have he : OpenRuleEvaluates (R := wholeDiagramRules C.spec R) (Γ := Γ)
      (fun j => drop C.spec _ (z j)) (F.rule r p)
      (restrictData C _ (drop P _
        ((wholeDiagramRules (spec P) R).interpret r ⟨(p,x),d⟩))) := by
    have a := funext fun j => drop_inner C _ (x j)
    exact a.symm ▸ h
  exact restore_eval C.spec z he _ (drop_inner C _ _).symm


end Tensor
end SHIGURE.Transport.Constraint
