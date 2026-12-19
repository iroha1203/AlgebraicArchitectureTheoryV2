import Formal.SHIGURE.Part5.Transport.ConstraintReading
import Formal.SHIGURE.Part5.Transport.ConstraintEdge
import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 構成14.10c　許容記録が定める意味射

## Implementation notes

構文の正規形から全代数上の独立な意味図式へ移り、そこから一つの生成辺を読む。
途中で翻訳添字や比較行列を捨てない。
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
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

open FinitePolynomialConditional PolynomialTotalTerminals

/-- 全ての許容記録と指定された行列比較。 -/
abbrev Admitted (R : Type u) [CommRing R] [Algebra k R] :=
  AdmissibleGroupoid (data D R) (rules D R).Q

/-- 許容記録の係数配列と全比較を取り出す。 -/
def forget (R : Type u) [CommRing R] [Algebra k R] : Admitted D R ⥤ Record D R :=
  (show ObjectProperty (Record D R) from
    (rules D R).Q (indexedDiagramRuleShape D.spec).outputType).ι

/-- 選んだ生成辺の意味射を、全ての比較の上で読む。 -/
def meaning (R : Type u) [CommRing R] [Algebra k R] (e : D.shape.Edge) :
    Admitted D R ⥤ ChangeGroupoid (TotalCategory (polynomialTotalSemantics R)) := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  let H : Record D R ⥤ IndexedSemanticDiagram D.spec (R := R) :=
    indexedCandidateEvaluation (R := R) D.spec D.shape D.same D.original
  exact forget D R ⋙ H ⋙ edgeReadout D.spec D.shape D.same D.original e

/-- 両端と意味射を同時に移す標準比較。 -/
def endpoints (e : D.shape.Edge) (b : R →ₐ[k] S) :
    (reading D b).admitted ⋙ meaning D S e ≅
      meaning D R e ⋙ mapChanges (totalFunctor b.toRingHom) := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
  let H : Record D R ⥤ IndexedSemanticDiagram D.spec (R := R) :=
    indexedCandidateEvaluation (R := R) D.spec D.shape D.same D.original
  let h : H ⋙ indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b ≅
      send D b ⋙ (show Record D S ⥤ IndexedSemanticDiagram D.spec (R := S) from
        indexedCandidateEvaluation (R := S) D.spec D.shape D.same D.original) :=
    indexedCandidateCoefficientEvaluationIso D.spec D.shape D.same D.original b
  exact CategoryTheory.Functor.isoWhiskerLeft (forget D R)
    (CategoryTheory.Functor.isoWhiskerRight h.symm
      (edgeReadout (R := S) D.spec D.shape D.same D.original e) ≪≫
      CategoryTheory.Functor.isoWhiskerLeft H (edgeIso D e b))

end SHIGURE.Transport.Constraint
