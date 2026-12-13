import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentOriginalWholeHom

/-! # The actual endpoint of a comparison of independent original executions -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (B : IndependentMarkedDiagram Q T)
    (la : A.OriginalRelations) (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (h : OriginalRestrictedRelations B ρ)
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (W : IndependentOriginalWholeHom A B la ρ h α) (z : P.shape.Vertex)

/-- Use the named path quotient of Definition 8.5 to locate the component read by
readIndependentEndpoint. -/
private abbrev wholeVertex := (Quotient.functor P.shape.NamedRelation).obj z

/-- Classify the same actual native endpoint, using the independently
given primitive models and its original theory isomorphism. -/
noncomputable def readIndependentEndpoint :
    SheafPolynomialEndpointIso (a z) (A.model z) (B.model (ρ.obj z)) :=
  (boundedModeEndpoint_surjective (a z) (α z) (ha z) (A.model z) (B.model (ρ.obj z))
    (TotalEndpointIso.ofIso (W.val.app (wholeVertex (P := P) z))) (W.property z)).choose

/-- The original endpoint readout retains both directions of the actual
comparison of the independent Execution objects. -/
theorem readIndependentEndpoint_spec :
    boundedModeEndpoint (a z) (α z) (ha z) (A.model z) (B.model (ρ.obj z))
      (readIndependentEndpoint A B la ρ h a α ha W z) =
        TotalEndpointIso.ofIso (W.val.app (wholeVertex (P := P) z)) :=
  (boundedModeEndpoint_surjective (a z) (α z) (ha z) (A.model z) (B.model (ρ.obj z))
    (TotalEndpointIso.ofIso (W.val.app (wholeVertex (P := P) z))) (W.property z)).choose_spec

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
