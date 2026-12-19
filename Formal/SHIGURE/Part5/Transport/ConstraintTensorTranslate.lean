import Formal.SHIGURE.Part5.Transport.ConstraintTensorStep
import Formal.SHIGURE.Part5.Transport.ConstraintTensorErase

/-!
# 構成14.10c　開いた式の全体にわたる追加条件の復元

## Implementation notes

後続規則の全ての入力は組立前の型である。よって最終値だけが追加条件を満たせば、内部の全ての値を復元して同じ構文木を評価できる。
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

/-- 開いた多項式の式がテンソル候補を返すとき、追加条件を課す構文の同じ式が評価できる。 -/
theorem restore_eval {n : ℕ} {Γ : Fin n → DiagramRuleType P}
    (z : (j : Fin n) → diagramRuleData (spec P) R (Γ j))
    {i : (diagramRuleShape P).TypeName} {e : OpenRuleExpr (wholeDiagramRules P R) Γ i}
    {x : (wholeDiagramRules P R).Data i}
    (h : OpenRuleEvaluates (R := wholeDiagramRules P R) (Γ := Γ) (fun j => drop P _ (z j)) e x) :
    ∀ c : diagramRuleData (spec P) R i, x = drop P i c →
      OpenRuleEvaluates z (e.translate (restore P R)) c := by
  induction h with
  | var j =>
    intro c eq
    have a : z j = c := drop_injective P _ eq
    subst c
    exact .var j
  | app r p children values _ defined ih =>
    intro c eq
    obtain ⟨y,rfl⟩ := before_surjective P r values
    exact (restore_step P r p y defined c eq).substitute
      (fun j => (children j).translate (restore P R)) z (fun j => ih j (y j) rfl)


end Tensor
end SHIGURE.Transport.Constraint
