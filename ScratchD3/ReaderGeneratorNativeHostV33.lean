import ScratchD3.ReaderGeneratorNaturalityHostV33

/-! # Original native generator record from its exact component and naturality

The NatTrans record consumes only the independently checked original app
and original naturality theorem. Its constructor performs no actual model
conversion or proof rewriting. The path/flip terminal remains unchanged.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The same original ordinary H and its original all-comparison square
form the native generator family, without any new completion input. -/
def polynomialVertexGeneratorFamily :
    P.shape.Vertex ⥤q (SemanticDiagram P R ⥤
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) where
  obj v := polynomialExecutionVertexTotal P v
  map {v w} e := {
    app := polynomialVertexGeneratorApp P e
    naturality := polynomialVertexGenerator_naturality P e }

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
