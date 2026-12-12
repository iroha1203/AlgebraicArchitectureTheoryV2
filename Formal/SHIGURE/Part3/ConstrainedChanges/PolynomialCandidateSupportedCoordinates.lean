import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedMonomials

/-! # Retained coordinate names in the context square of Theorem 8.6

## Implementation notes

The coordinate type of `supportedDiagramSpec` is already available from
the supported translations, before its fixed and extra conditions are
imposed. Using that type here lets the bijection transport the labels of
fixed coordinates as well. Polynomial substitution alone would leave
the section attached to each of those labels unspecified.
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

/-- Forward map for Theorem 8.6. Construction 7.5 supplies the selected
input names and the target sort of each retained state matrix. Definition
8.5 supplies the degree and the original independent parameter label. -/
private def selectCoordinate : retainedDiagramCoordinates P U → TargetCoord
  | ⟨.inl ⟨v, .inl ⟨f, j, ν⟩⟩, h⟩ =>
      .inl ⟨v, .inl ⟨⟨f, h⟩, j, (supportedMonomialEquiv
        (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, h⟩)
        ((P.degree v).total f)).symm ν⟩⟩
  | ⟨.inl ⟨v, .inr ⟨q, j, ν⟩⟩, h⟩ =>
      .inl ⟨v, .inr ⟨⟨q, h⟩, j, (supportedMonomialEquiv
        (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q, h⟩)
        ((P.degree v).quantity q)).symm ν⟩⟩
  | ⟨.inr (.inl ⟨e, s, i, j⟩), h⟩ => .inr (.inl ⟨e, ⟨s, h.1⟩, i, j⟩)
  | ⟨.inr (.inr ⟨p, j⟩), h⟩ => .inr (.inr ⟨⟨p, h⟩, j⟩)

/-- Inverse map for Theorem 8.6. The translation support of Construction
7.5 gives membership of the matrix target sort, and the ordered input
equivalences recover the monomial indices of Definition 8.5. -/
private def originalCoordinate : TargetCoord → retainedDiagramCoordinates P U
  | .inl ⟨v, .inl ⟨f, j, ν⟩⟩ =>
      ⟨.inl ⟨v, .inl ⟨f.val, j, supportedMonomialEquiv
        (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f)
        ((P.degree v).total f.val) ν⟩⟩, f.property⟩
  | .inl ⟨v, .inr ⟨q, j, ν⟩⟩ =>
      ⟨.inl ⟨v, .inr ⟨q.val, j, supportedMonomialEquiv
        (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q)
        ((P.degree v).quantity q.val) ν⟩⟩, q.property⟩
  | .inr (.inl ⟨e, s, i, j⟩) =>
      ⟨.inr (.inl ⟨e, s.val, i, j⟩),
        ⟨s.property, ((diagramSelectedEquationEdge P U trees closed e).onSort s).property⟩⟩
  | .inr (.inr ⟨p, j⟩) => ⟨.inr (.inr ⟨p.val, j⟩), p.property⟩

/-- Coordinate API for Theorem 8.6. For the finite data of Definition 8.5
and the supported translations of Construction 7.5, every retained label
is exactly one coordinate of the selected diagram, and conversely. -/
def selectedCoordinateEquiv : retainedDiagramCoordinates P U ≃ TargetCoord where
  toFun := selectCoordinate P U trees closed
  invFun := originalCoordinate P U trees closed
  left_inv := by
    rintro ⟨(⟨v, (⟨f, j, ν⟩ | ⟨q, j, ν⟩)⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)), h⟩
    · apply Subtype.ext
      exact congrArg (fun μ => (show P.Coordinate from .inl ⟨v, .inl ⟨f, j, μ⟩⟩))
        ((supportedMonomialEquiv
          (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, h⟩)
          ((P.degree v).total f)).apply_symm_apply ν)
    · apply Subtype.ext
      exact congrArg (fun μ => (show P.Coordinate from .inl ⟨v, .inr ⟨q, j, μ⟩⟩))
        ((supportedMonomialEquiv
          (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q, h⟩)
          ((P.degree v).quantity q)).apply_symm_apply ν)
    · rfl
    · rfl
  right_inv := by
    rintro (⟨v, (⟨f, j, ν⟩ | ⟨q, j, ν⟩)⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩))
    · exact congrArg (fun μ => (show TargetCoord from .inl ⟨v, .inl ⟨f, j, μ⟩⟩))
        ((supportedMonomialEquiv
          (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f)
          ((P.degree v).total f.val)).symm_apply_apply ν)
    · exact congrArg (fun μ => (show TargetCoord from .inl ⟨v, .inr ⟨q, j, μ⟩⟩))
        ((supportedMonomialEquiv
          (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q)
          ((P.degree v).quantity q.val)).symm_apply_apply ν)
    · rfl
    · rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
