import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedCoordinates

/-! # Generic readout of a retained coordinate in Theorem 8.6

## Implementation notes

The identity is in the polynomial ring used by `supportedDiagramSpec`.
Specializing first to a semantic diagram with strictly fixed reducts
would exclude the independently marked affine tests of Definition 8.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

local notation "TargetCoord" => selectedDiagramCoordinate P U trees closed

/-- Theorem 8.6, step 5. For the finite coefficients of Definition 8.5
and the translation supports of Construction 7.5, the actual generic
readout is the variable indexed by the retained coordinate equivalence.
This lets each fixed scalar and each additional polynomial use the same
coordinate restriction over any commutative base ring. -/
theorem selectedCoordinate_X (c : retainedDiagramCoordinates P U) :
    selectedDiagramCoordinateRead P U trees closed c =
      MvPolynomial.X (selectedCoordinateEquiv P U trees closed c) := by
  rcases c with ⟨(⟨v, (⟨f, j, ν⟩ | ⟨q, j, ν⟩)⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)), h⟩
  · exact supportedMonomialEquiv_coeff
      (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, h⟩)
      ((P.degree v).total f)
      (fun μ => MvPolynomial.X (R := k)
        (show TargetCoord from .inl ⟨v, .inl ⟨⟨f, h⟩, j, μ⟩⟩)) ν
  · exact supportedMonomialEquiv_coeff
      (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q, h⟩)
      ((P.degree v).quantity q)
      (fun μ => MvPolynomial.X (R := k)
        (show TargetCoord from .inl ⟨v, .inr ⟨⟨q, h⟩, j, μ⟩⟩)) ν
  · rfl
  · rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
