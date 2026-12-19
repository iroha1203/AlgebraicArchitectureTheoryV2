import Formal.SHIGURE.Part5.Transport.ConstraintTensorRoot

/-!
# 構成14.10c　原始規則の定義域と解釈式の復元

## Implementation notes

各原始規則の出力を固定してから、入力ごとの多重線形条件の検査を戻す。部分式で完成した候補が要求されることはない。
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

/-- 葉からなる一つの規則の引数を、それぞれ検査前の式で読む。 -/
def before (r : DiagramRule P) (y : inputs P r R) :=
  fun j => drop P _ (y j)

/-- どの規則の引数も追加条件を課す表示に戻る。 -/
theorem before_surjective (r : DiagramRule P) :
    Function.Surjective (before P (R := R) r) := by
  intro x
  have surj (j : Fin ((diagramRuleShape P).arity r)) :
      Function.Surjective (drop P (R := R) ((diagramRuleShape P).inputType r j)) := by
    obtain ⟨s,e⟩ := leaf_input P r j
    rw [e]
    exact drop_surjective P s
  exact ⟨fun j => (surj j (x j)).choose, funext fun j => (surj j (x j)).choose_spec⟩

/-- 追加の検査を通る出力を持つ任意の原始規則は、同じ入力からその出力を実際に計算する。 -/
theorem restore_step (r : DiagramRule P) (p : (wholeDiagramRules P R).Parameter r)
    (y : inputs P r R) (d : (p,before P r y) ∈ (wholeDiagramRules P R).domain r)
    (c : diagramRuleData (spec P) R ((diagramRuleShape P).resultType r))
    (e : (wholeDiagramRules P R).interpret r ⟨(p,before P r y),d⟩ = drop P _ c) :
    OpenRuleEvaluates y ((restore P R).rule r p) c := by
  cases r with
  | assemble => exact restore_root P p y d c e
  | vertex v a =>
    have z : (p,y) ∈ (wholeDiagramRules (spec P) R).domain (DiagramRule.vertex v a) := d
    have eq : (wholeDiagramRules (spec P) R).interpret (DiagramRule.vertex v a)
        ⟨(p,y),z⟩ = c := e
    rw [← eq]
    exact OpenRuleEvaluates.app (R := wholeDiagramRules (spec P) R) (DiagramRule.vertex v a)
      p (fun j => .var j) y (fun j => .var j) z
  | scalar =>
    have eq : p = c := e
    rw [← eq]
    exact OpenRuleEvaluates.app (R := wholeDiagramRules (spec P) R) DiagramRule.scalar
      p (fun j => Fin.elim0 j) y (fun j => Fin.elim0 j) (Set.mem_univ _)


end Tensor
end SHIGURE.Transport.Constraint
