import ScratchD3.ReaderFlipGenericHostV32

/-! # Exact original V32 native generator prefix

This scratch-only snapshot checks the unchanged original native NatTrans
constructor after the generic prefix has a full independent normal receipt.
It supplies no new model, completed comparison or preservation premise.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Each original ordinary H is a natural transformation between the same
native vertex functors. Its naturality is the already accepted original
whole square, on all original lawful records and every original gamma. -/
def polynomialVertexGeneratorFamily :
    P.shape.Vertex ⥤q (SemanticDiagram P R ⥤
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) where
  obj v := polynomialExecutionVertexTotal P v
  map {v w} e := {
    app D := PolynomialTotalTerminals.diagramTotalChange D ⟨v, w, e⟩
    naturality := by
      intro D E a
      have comparison := polynomialExecution_generator_square P a ⟨v, w, e⟩
      dsimp only [polynomialExecutionVertexTotal, functorOfPointwiseHEq,
        Pseudofunctor.CoGrothendieck.category] at comparison ⊢
      exact comparison }

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
