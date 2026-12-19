import Formal.SHIGURE.Part5.Transport.RestrictionData

/-!
# 構成14.10c　開いた置換木におけるパラメータと値の整合

## Implementation notes

第8章の文脈置換をそのまま使い、係数変更したパラメータを含む木に制限済みの入力を渡す。
各演算の定義域と解釈の等式により、引用時の式の選択に依存しない値を得る。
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
namespace Restriction
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {D : Input k} (C : Plan D)

/-- 添字付きの開いた置換。元の入力の位置と宣言制限による型の変化を保持する。 -/
abbrev trees (R : Type u) [CommRing R] [Algebra k R] :
    RuleExpressionSubstitution (data D R) (data (smaller C) R) :=
  indexedDiagramContextSubstitution (R := R) D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units)

/-- 係数変更した規則のパラメータから生成される置換木を、先に宣言制限した
入力の像で評価する。結果は、もとの置換の値に係数変更を施したものになる。 -/
theorem tree_square (b : R →ₐ[k] S) (r : IndexedDiagramRule D.spec) (x : (data D R).domain r) :
    OpenRuleEvaluates (R := data (smaller C) S)
      (Γ := fun j => typeSelect C ((indexedDiagramRuleShape D.spec).inputType r j))
      (fun j => (change (smaller C) b).onData _ (dataSelect C _ (x.val.2 j)))
      ((trees C S).rule r ((change D b).onParameter r x.val.1))
      ((change (smaller C) b).onData _ (dataSelect C _ ((data D R).interpret r x))) := by
  have e := indexedDiagramContextSubstitution_sound (R := S) D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units)
    r ((change D b).onParameter r x.val.1) (fun j => (change D b).onData _ (x.val.2 j))
      ((change D b).domain_mem r x)
  have h (j) := data_square C b _ (x.val.2 j)
  erw [← data_square C b _ ((data D R).interpret r x), (change D b).interpret_comm, ← funext h]
  exact e

end Restriction
end SHIGURE.Transport.Constraint
