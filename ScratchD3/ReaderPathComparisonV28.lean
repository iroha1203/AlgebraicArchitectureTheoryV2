import ScratchD3.ReaderHostV27

/-! # Isolated original whole polynomial path comparison

This scratch-only packet consumes the accepted V27 prefix. It inserts the
internally proved original object equality before each native vertex iso,
so the component has the exact original path-functor source/target type.
The existing generator square and original H are retained unchanged.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The original path reader and original vertex reader have precisely
the same total model. This is proved at a single object before constructing
any comparison, using the same original D.models and original rank. -/
private theorem originalPolynomialPathVertex_object (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    (ordinaryPolynomialPathDiagram P D.toNaturalDiagramData).obj v =
      (polynomialExecutionVertexTotal P v).obj D := rfl

/-- The original native vertex comparison is given the exact path-reader
endpoint types by the internally proved original object equalities. It is
still the same native iso, conjugated only by these equality transports. -/
private def originalPolynomialPathVertexComparison {D E : SemanticDiagram P R}
    (a : D ⟶ E) (v : P.shape.Vertex) :
    (ordinaryPolynomialPathDiagram P D.toNaturalDiagramData).obj v ≅
      (ordinaryPolynomialPathDiagram P E.toNaturalDiagramData).obj v :=
  eqToIso (originalPolynomialPathVertex_object P D v) ≪≫
    (polynomialExecutionVertexTotal P v).mapIso (asIso a) ≪≫
      (eqToIso (originalPolynomialPathVertex_object P E v)).symm

/-- The same original whole comparison is natural on all ordinary paths,
with no restriction of generator H to invertible maps. -/
def originalPolynomialPathComparison {D E : SemanticDiagram P R} (a : D ⟶ E) :
    ordinaryPolynomialPathDiagram P D.toNaturalDiagramData ≅
      ordinaryPolynomialPathDiagram P E.toNaturalDiagramData :=
  pathComparisonOfGenerators _ _
    (originalPolynomialPathVertexComparison P a) (by
      intro v w e
      rw [ordinaryPolynomialPathDiagram_generator P D.toNaturalDiagramData ⟨v, w, e⟩,
        ordinaryPolynomialPathDiagram_generator P E.toNaturalDiagramData ⟨v, w, e⟩]
      rw [polynomialExecution_original_generator P D ⟨v, w, e⟩,
        polynomialExecution_original_generator P E ⟨v, w, e⟩]
      have comparison := (polynomialExecution_generator_square P a ⟨v, w, e⟩).symm
      dsimp only [originalPolynomialPathVertexComparison, polynomialExecutionVertexTotal,
        functorOfPointwiseHEq, Functor.mapIso, asIso, eqToIso, Iso.trans, Iso.symm,
        ordinaryPolynomialPathDiagram, Paths.lift, PolynomialTotalTerminals.diagramTotalModel]
        at comparison ⊢
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact comparison)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
