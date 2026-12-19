import Formal.SHIGURE.Part5.Transport.ConstraintTensorExpand
import Formal.SHIGURE.Part5.Transport.ConstraintTensorOpen

/-!
# 構成14.10c　生記録を出力する組立・係数変更と宣言制限

## Implementation notes

最終添字を付けるまでの構文木には正規形と同じ各原始規則を使う。生記録への展開と宣言制限の可換式を全型に適用する。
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

/-- どの型でも、テンソル記録を生の表示に展開するときの宣言制限は一致する。 -/
theorem expose_select (t : IndexedDiagramRuleType (input D).spec)
    (x : (data (input D) R).Data t) :
    expose (input (smaller C)) (typeSelect C t) (dataSelect C t x) =
      rawDataSelect C t (expose (input D) t x) := by
  rcases t with _ | ⟨i,t⟩
  · exact normal_select C x
  rfl

/-- 生記録を出力する開いた規則木の宣言制限。 -/
def rawTrees (R : Type u) [CommRing R] [Algebra k R] :
    RuleExpressionSubstitution (rawData (input D) R) (rawData (input (smaller C)) R) where
  onType := typeSelect C
  rule r p := ((trees C R).rule r p).translate (exposeTrees (input (smaller C)) R)

/-- 出力値を等しい値と取り替える。 -/
private theorem adjust {A : RuleShape.{u}} {X : RuleData.{u,u} A}
    {n : ℕ} {Γ : Fin n → A.TypeName} {z : ∀ j, X.Data (Γ j)} {t : A.TypeName}
    {a : OpenRuleExpr X Γ t} {y y' : X.Data t} (e : y = y') (h : OpenRuleEvaluates z a y) :
    OpenRuleEvaluates z a y' := e ▸ h

/-- 生記録版の全原始規則で定義域と解釈式が保存される。 -/
theorem rawTrees_sound :
    RuleExpressionSubstitutionSound (rawTrees C R) (rawDataSelect C) := by
  have h := RuleExpressionSubstitution.comp_sound
    (exposeTrees (input (smaller C)) R) (trees C R) (dataSelect C)
    (expose (input (smaller C))) (trees_sound C) (expose_sound _)
  have ho (r : IndexedDiagramRule (input D).spec) (p : (data (input D) R).Parameter r)
      (x : (j : Fin ((indexedDiagramRuleShape (input D).spec).arity r)) →
        (data (input D) R).Data ((indexedDiagramRuleShape (input D).spec).inputType r j))
      (d : (p,x) ∈ (data (input D) R).domain r) :=
    h r p x d
  intro r p x d
  rcases r with ⟨i,r⟩ | i
  · exact ho (.inl ⟨i,r⟩) p x d
  · have e := ho (.inr i) p x d
    exact adjust (expose_select C none ((data (input D) R).interpret (.inr i) ⟨(p,x),d⟩)) e


/-- 設定14.9(4) を原始規則による生記録の解釈式で照合する。 -/
theorem rawTree_square (b : R →ₐ[k] S) (r : IndexedDiagramRule (input D).spec)
    (x : (rawData (input D) R).domain r) :
    OpenRuleEvaluates (R := rawData (input (smaller C)) S)
      (Γ := fun j => typeSelect C ((indexedDiagramRuleShape (input D).spec).inputType r j))
      (fun j => (rawChange (input (smaller C)) b).onData _ (rawDataSelect C _ (x.val.2 j)))
      ((rawTrees C S).rule r ((rawChange (input D) b).onParameter r x.val.1))
      ((rawChange (input (smaller C)) b).onData _
        (rawDataSelect C _ ((rawData (input D) R).interpret r x))) := by
  have e := rawTrees_sound C r ((rawChange (input D) b).onParameter r x.val.1)
    (fun j => (rawChange (input D) b).onData _ (x.val.2 j)) ((rawChange (input D) b).domain_mem r x)
  have h (j) := rawData_square C b _ (x.val.2 j)
  erw [← rawData_square C b _ ((rawData (input D) R).interpret r x),
    (rawChange (input D) b).interpret_comm, ← funext h]
  exact e


end Tensor
end SHIGURE.Transport.Constraint
