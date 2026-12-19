import Formal.SHIGURE.Part5.Transport.ConstraintTensorRestore

/-!
# 構成14.10c　テンソル候補を返す根の評価

## Implementation notes

多項式の組立で得た出力が追加の検査を通るとき、同じ入力を使ったテンソル版の組立の定義域と結果を得る。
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

/-- 元の型で見た組立位置の値。 -/
abbrev inputs (r : DiagramRule P) (R : Type u) [CommRing R] [Algebra k R] :=
  (j : Fin ((diagramRuleShape P).arity r)) →
    diagramRuleData (spec P) R ((diagramRuleShape P).inputType r j)

/-- 根の入力を型の一致で読み替える。 -/
def assembleValues (y : inputs P DiagramRule.assemble R) (j : Fin (Nat.card (DiagramAssemblySlot P))) :
    diagramRuleData (spec P) R
      (diagramAssemblyType (spec P) ((diagramAssemblyEnumeration P).symm j)) :=
  cast (congrArg (diagramRuleData (spec P) R)
    (assembly_type P ((diagramAssemblyEnumeration P).symm j)).symm) (y j)

/-- 組立の置換木の変数は指定された値を取る。 -/
theorem restore_root (p : (wholeDiagramRules P R).Parameter DiagramRule.assemble)
    (y : inputs P DiagramRule.assemble R)
    (d : (p,fun j => drop P _ (y j)) ∈ (wholeDiagramRules P R).domain DiagramRule.assemble)
    (c : CandidateDiagram (spec P) R)
    (e : (wholeDiagramRules P R).interpret DiagramRule.assemble ⟨(p,fun j => drop P _ (y j)),d⟩ =
      Tensor.forget (P := P) c) :
    OpenRuleEvaluates y ((restore P R).rule DiagramRule.assemble p) c := by
  obtain ⟨h,eq⟩ := assembly_lift P (R := R) (fun j => drop P _ (y j)) (assembleValues P y)
    (fun j => by simp only [assembleValues, cast_cast, cast_eq]) d c e
  rw [← eq]
  exact OpenRuleEvaluates.app (R := wholeDiagramRules (spec P) R) DiagramRule.assemble p
    (fun j => takeVar _ j (assembly_type P ((diagramAssemblyEnumeration P).symm j)).symm)
    (assembleValues P y)
    (fun j => takeVar_eval (wholeDiagramRules (spec P) R)
      (Γ := fun m => diagramAssemblyType P ((diagramAssemblyEnumeration P).symm m)) j (assembly_type P ((diagramAssemblyEnumeration P).symm j)).symm y) h


end Tensor
end SHIGURE.Transport.Constraint
