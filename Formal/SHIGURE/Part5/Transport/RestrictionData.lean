import Formal.SHIGURE.Part5.Transport.RestrictionSlots
import Formal.SHIGURE.Part5.Transport.RestrictionRaw

/-!
# 構成14.10c　全規則の型ごとの可換式

## Implementation notes

原始算術とスカラー、頂点記録、組立済みの各翻訳の出力を別々に照合する。
最後の添字付けで、検査前の記録と正規形のそれぞれに可換式を与える。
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

variable {P : PolynomialDiagramSpec k} {D : Input k}

/-- 許容図式を宣言制限してから係数を変えても同じ座標を得る。 -/
theorem cut_change (C : Selection P) (b : R →ₐ[k] S) (x : CandidateDiagram P R) :
    cut C (x.mapCoefficients b) = (cut C x).mapCoefficients b := by
  have h := indexedCoefficient_candidate_fiber (fun _ : Discrete PUnit.{u+1} => P) b
    ⟨⟨PUnit.unit⟩,x⟩
  rw [fiberObject_eq] at h
  exact (congrArg (diagramContextCandidate P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units) h.symm).trans
    (diagramContextCandidate_baseChange P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units x.toSemantic b)

/-- 組立前後の各規則型での係数変更と制限。 -/
theorem restrictData_change (C : Selection P) (b : R →ₐ[k] S)
    (t : DiagramRuleType P) (x : diagramRuleData P R t) :
    restrictData C t (wholeDiagramCoefficientData b t x) =
      wholeDiagramCoefficientData b (typ C t) (restrictData C t x) := by
  rcases t with _ | (⟨v,_ | s⟩ | _)
  · exact cut_change C b x
  · exact record_change C v b x
  · exact slot_change C v s b x
  · rfl

variable (C : Plan D)

/-- 添字付けを含む文脈制限での型の作用。 -/
def typeSelect : IndexedDiagramRuleType D.spec → IndexedDiagramRuleType (smaller C).spec :=
  (indexedDiagramContextSubstitution (R := k) D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units)).onType

/-- 第8章の開いた式の置換がもつ値の作用。 -/
def dataSelect (t : IndexedDiagramRuleType D.spec) :
    (data D R).Data t → (data (smaller C) R).Data (typeSelect C t) :=
  indexedDiagramContextRuleData (R := R) D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) t

/-- 添字付きの全型の正方形。 -/
theorem data_square (b : R →ₐ[k] S) (t : IndexedDiagramRuleType D.spec) (x : (data D R).Data t) :
    dataSelect C t ((change D b).onData t x) =
      (change (smaller C) b).onData (typeSelect C t) (dataSelect C t x) := by
  rcases t with _ | ⟨i,t⟩
  · let a : IndexedDiagramCandidate D.spec R := x
    exact congrArg (fun c => (⟨a.1,c⟩ : IndexedDiagramCandidate (smaller C).spec S))
      (cut_change (C.atIndex a.1) b a.2)
  exact restrictData_change (C.atIndex i) b t x

/-- 生記録を出力とする場合の全型の作用。 -/
def rawDataSelect : (t : IndexedDiagramRuleType D.spec) →
    (rawData D R).Data t → (rawData (smaller C) R).Data (typeSelect C t)
  | none,x => rawSelect C x
  | some ⟨i,t⟩,x => restrictData (C.atIndex i) t x

/-- 設定14.9(4) の第一の式。出力が不許容でも成立する。 -/
theorem rawData_square (b : R →ₐ[k] S) (t : IndexedDiagramRuleType D.spec)
    (x : (rawData D R).Data t) :
    rawDataSelect C t ((rawChange D b).onData t x) =
      (rawChange (smaller C) b).onData (typeSelect C t) (rawDataSelect C t x) := by
  rcases t with _ | ⟨i,t⟩
  · exact rawSelect_change C b x
  exact restrictData_change (C.atIndex i) b t x

end Restriction
end SHIGURE.Transport.Constraint
