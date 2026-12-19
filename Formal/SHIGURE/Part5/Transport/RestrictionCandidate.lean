import Formal.SHIGURE.Part5.Transport.RestrictionPlan
import Formal.SHIGURE.Part5.Transport.ConstraintReading

/-!
# 構成14.10c　正規形の宣言制限と係数変更

## Implementation notes

第8章の独立な意味図式による制限を、候補との同値を通して行列比較上で読む。
対象については単元条件の逆元も含めて二通りの合成が一致する。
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

/-- 正規形の各頂点・各比較を制限する関手。 -/
def select (R : Type u) [CommRing R] [Algebra k R] : Record D R ⥤ Record (smaller C) R :=
  indexedCandidateContextFunctor (R := R) D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support

/-- 第8章で指定した全比較上の交換同型。 -/
def compare (b : R →ₐ[k] S) :
    send D b ⋙ select C S ≅ select C R ⋙ send (smaller C) b :=
  indexedCandidateContextCoefficientIso D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support b

/-- 一つの翻訳での正規形の制限。 -/
def cut {P : PolynomialDiagramSpec k} (C : Selection P) (x : CandidateDiagram P R) :
    CandidateDiagram C.spec R :=
  diagramContextCandidate P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units x.toSemantic

/-- 添字付き制限関手の対象は、同じ翻訳での正規形の制限になる。 -/
theorem select_obj (x : Record D R) :
    (select C R).obj x = (⟨x.1,cut (C.atIndex x.1) x.2⟩ : IndexedDiagramCandidate (smaller C).spec R) :=
  indexedCandidateContextFunctor_object D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support x

/-- 二通りの変更の後で、許容記録の全ての座標は厳密に一致する。 -/
theorem select_change (b : R →ₐ[k] S) (x : Record D R) :
    (select C S).obj ((send D b).obj x) = (send (smaller C) b).obj ((select C R).obj x) := by
  rw [select_obj,select_obj]
  let A := C.atIndex x.1
  apply congrArg (fun c => (⟨x.1,c⟩ : IndexedDiagramCandidate (smaller C).spec S))
  have h := indexedCoefficient_candidate_fiber D.spec b x
  rw [fiberObject_eq] at h
  exact (congrArg (diagramContextCandidate _ A.names A.trees A.closed A.sorts
    A.totals A.quantities A.extra A.units) h.symm).trans
      (diagramContextCandidate_baseChange _ A.names A.trees A.closed A.sorts
        A.totals A.quantities A.extra A.units x.2.toSemantic b)

end Restriction
end SHIGURE.Transport.Constraint
