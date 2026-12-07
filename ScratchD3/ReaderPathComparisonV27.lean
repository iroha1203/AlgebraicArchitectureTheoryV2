import ScratchD3.ReaderHostV27

/-! # Isolated original whole polynomial path comparison

This scratch-only packet tests exactly the original V27 path-comparison
constructor against the separately checked prefix artifact. It introduces
no new data or mathematical premise and preserves the original body bytewise.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The same original whole comparison is natural on all ordinary paths,
with no restriction of generator H to invertible maps. -/
def originalPolynomialPathComparison {D E : SemanticDiagram P R} (a : D ⟶ E) :
    ordinaryPolynomialPathDiagram P D.toNaturalDiagramData ≅
      ordinaryPolynomialPathDiagram P E.toNaturalDiagramData :=
  pathComparisonOfGenerators _ _
    (fun v => (polynomialExecutionVertexTotal P v).mapIso (asIso a)) (by
      intro v w e
      rw [ordinaryPolynomialPathDiagram_generator P D.toNaturalDiagramData ⟨v, w, e⟩,
        ordinaryPolynomialPathDiagram_generator P E.toNaturalDiagramData ⟨v, w, e⟩]
      rw [polynomialExecution_original_generator P D ⟨v, w, e⟩,
        polynomialExecution_original_generator P E ⟨v, w, e⟩]
      have comparison := (polynomialExecution_generator_square P a ⟨v, w, e⟩).symm
      dsimp only [polynomialExecutionVertexTotal, functorOfPointwiseHEq,
        Functor.mapIso, asIso, ordinaryPolynomialPathDiagram, Paths.lift,
        PolynomialTotalTerminals.diagramTotalModel] at comparison ⊢
      exact comparison)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
