import ScratchD3.ReaderGeneratorAppHostV33

/-! # Isolated original generator naturality

The original accepted Host square is consumed for the same component function.
This snapshot registers its quantified naturality independently of the
NatTrans constructor, retaining every original comparison and ordinary H.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The original whole square holds for the same original component on
all lawful semantic records and every native whole comparison. -/
theorem polynomialVertexGenerator_naturality {v w : P.shape.Vertex} (e : v ⟶ w)
    {D E : SemanticDiagram P R} (a : D ⟶ E) :
    (polynomialExecutionVertexTotal P v).map a ≫ polynomialVertexGeneratorApp P e E =
      polynomialVertexGeneratorApp P e D ≫ (polynomialExecutionVertexTotal P w).map a := by
  have comparison := polynomialExecution_generator_square P a ⟨v, w, e⟩
  dsimp only [polynomialVertexGeneratorApp, polynomialExecutionVertexTotal,
    functorOfPointwiseHEq, Pseudofunctor.CoGrothendieck.category] at comparison ⊢
  exact comparison

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
