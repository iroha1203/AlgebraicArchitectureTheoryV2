import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramTerminals
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticPrimitiveBlocks
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticResidualSupport

/-! # Dependence of an arithmetic residual on the retained diagram coordinates -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

/-- Two substitutions agreeing on the retained coordinates give the same
polynomial residual for a Law whose declarations were retained. -/
theorem retained_residual (v : P.shape.Vertex) (i : L.Name v)
    (hi : ArithmeticSupport.names (P := diagramPresentation P v) (L.law v i) ⊆
      (U v).declarations)
    (f g : P.Ambient →ₐ[k] P.Ambient)
    (h : ∀ c ∈ retainedDiagramCoordinates P U, f (X c) = g (X c))
    (j : Fin (P.rank v (L.law v i).2.1)) :
    ((P.universalRaw.vertex v).baseChange f.toRingHom).arithmeticResidual
        (algebraMap k P.Ambient) (L.law v i).2.2 j =
      ((P.universalRaw.vertex v).baseChange g.toRingHom).arithmeticResidual
        (algebraMap k P.Ambient) (L.law v i).2.2 j := by
  letI : IsEmpty (diagramPresentation P v).signature.Rel := P.relationEmpty v
  letI : IsEmpty (diagramPresentation P v).signature.Partial := P.partialEmpty v
  refine ArithmeticSupport.arithmeticResidual_eq_of_names_subset
    (U := U v) (rank := P.rank v) _ _ _ ?_ ?_ (L.law v i) hi j
  · intro t ht
    unfold PolynomialDiagramSpec.RawData.vertex
    rw [← boundedPrimitivePolynomialEquiv_baseChange, ← boundedPrimitivePolynomialEquiv_baseChange]
    exact bounded_total_congr _ _ _ t (fun r m => h (.inl ⟨v, .inl ⟨t, r, m⟩⟩) ht)
  · intro q hq
    unfold PolynomialDiagramSpec.RawData.vertex
    rw [← boundedPrimitivePolynomialEquiv_baseChange, ← boundedPrimitivePolynomialEquiv_baseChange]
    exact bounded_quantity_congr _ _ _ q (fun r m => h (.inl ⟨v, .inr ⟨q, r, m⟩⟩) hq)

end SHIGURE.ConstrainedChanges.DiagramLaws
