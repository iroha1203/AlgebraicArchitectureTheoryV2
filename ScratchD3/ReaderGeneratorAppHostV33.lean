import ScratchD3.ReaderFlipGenericHostV32

/-! # Isolated original native generator component

This scratch-only data definition is exactly the original app function,
with its expected native vertex-functor endpoints exposed independently.
No naturality theorem or NatTrans record is registered in this snapshot.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Every original ordinary H, at its original independent lawful D,
with the exact endpoint type required by the existing vertex functors. -/
def polynomialVertexGeneratorApp {v w : P.shape.Vertex} (e : v ⟶ w) (D : SemanticDiagram P R) :
    (polynomialExecutionVertexTotal P v).obj D ⟶ (polynomialExecutionVertexTotal P w).obj D :=
  PolynomialTotalTerminals.diagramTotalChange D ⟨v, w, e⟩

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
