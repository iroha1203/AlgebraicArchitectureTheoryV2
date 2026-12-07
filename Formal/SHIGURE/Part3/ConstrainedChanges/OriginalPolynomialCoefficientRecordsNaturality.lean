import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientRecordSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientRecordReadouts

/-! # Coefficient naturality of the original polynomial Execution reader -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

/-- Coefficient change is natural on the two genuine Execution record
readers for every original whole comparison. -/
def originalPolynomialCoefficientExecutionRecordsIso :
    semanticDiagramCoefficientFunctor (P := P) b ⋙ originalPolynomialExecutionRecords P ≅
      originalPolynomialExecutionRecords P ⋙
        diagramMeaningTransport P.shape.Execution (totalFunctor b.toRingHom) :=
  @coreDiagramCoefficientRecordIso
    (SemanticDiagram P R) (SemanticDiagram P S) P.shape.Execution
    (TotalCategory (polynomialTotalSemantics R)) (TotalCategory (polynomialTotalSemantics S))
    (inferInstanceAs (Category (SemanticDiagram P R)))
    (inferInstanceAs (Category (SemanticDiagram P S)))
    (inferInstanceAs (Category P.shape.Execution))
    (Pseudofunctor.CoGrothendieck.category (F := polynomialTotalSemantics R))
    (Pseudofunctor.CoGrothendieck.category (F := polynomialTotalSemantics S))
    (semanticDiagramCoefficientFunctor (P := P) b)
    (originalPolynomialExecutionRecords (R := R) P)
    (originalPolynomialExecutionRecords (R := S) P)
    (totalFunctor b.toRingHom)
    (originalPolynomialCoefficientExecutionIso P b)
    (originalPolynomialCoefficientRecordSquare P b)
    (originalPolynomialCoefficientRecordReadouts P b)
    (originalPolynomialCoefficientRecordSquare_commutes P b)


end SHIGURE.ConstrainedChanges
end
