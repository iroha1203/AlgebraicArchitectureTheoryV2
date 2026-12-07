import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientRecordData

/-! # Coefficient naturality of the original polynomial Execution reader -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedCoefficients PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)

/-- The displayed coefficient square reads the exact arrows of the original readers. -/
theorem originalPolynomialCoefficientRecordReadouts :
    CoreDiagramCoefficientReadouts
      (semanticDiagramCoefficientFunctor (P := P) b)
      (originalPolynomialExecutionRecords (R := R) P)
      (originalPolynomialExecutionRecords (R := S) P)
      (totalFunctor b.toRingHom) (originalPolynomialCoefficientExecutionIso P b)
      (originalPolynomialCoefficientRecordSquare P b) where
  source _ _ := rfl
  target _ _ := rfl
  topReadout D E a v := polynomialCoefficientSourceMap_readout P b (D := D) (E := E) a v
  bottomReadout D E a v := polynomialCoefficientTargetMap_readout P b (D := D) (E := E) a v
  sideReadout := polynomialCoefficientVertexMap_readout P b

end SHIGURE.ConstrainedChanges
end
