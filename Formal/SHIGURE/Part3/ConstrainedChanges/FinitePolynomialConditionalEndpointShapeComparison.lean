import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShape
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointRetypingSquare

/-! # Squares of external endpoint identifications in literal vertex presentations -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "endpoint" => FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
local notation "vertex" => selectedVertex Q edge side
local notation "shapeAlpha" => fixedEndpointAlphaAtShape P Q same T edge side

/-- The shape readout of a generated native endpoint returns the same whole
original identification. -/
theorem fixedEndpointAlphaAtShape_of_shape (D E : IndexedSemanticDiagram P (R := R))
    (α : totalAtShape (P D.1) Q (same D.1) D.2 vertex ≅
      totalAtShape (P E.1) Q (same E.1) E.2 vertex) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    shapeAlpha E (endpointFiberObj endpoint ((endpoint).obj E) D
      (endpointIsoOfShape P Q same T edge side D E α)) = α := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact endpointIsoRetyping_roundTrip
    (endpointAtShapeIso P Q same T edge side D)
    (endpointAtShapeIso P Q same T edge side E) α

/-- Restoring after reading an arbitrary original endpoint retains its complete
external isomorphism, including the original theory and native state maps. -/
theorem endpointIsoOfShape_of_fixedEndpointAlphaAtShape (E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ x : EndpointFiber endpoint ((endpoint).obj E),
      endpointIsoOfShape P Q same T edge side x.fst E (shapeAlpha E x) = x.iso := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x
  apply Iso.ext
  apply Core.hom_ext
  exact congrArg Iso.hom (endpointIsoRetyping_roundTrip
    (endpointAtShapeIso P Q same T edge side x.fst).symm
    (endpointAtShapeIso P Q same T edge side E).symm x.iso.hom.iso)

/-- A square among the original common-shape identifications gives the same
square at actual endpoint objects, with a possibly different fixed target. -/
theorem fixedEndpointAlphaAtShape_square (E₀ E₁ : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {x : EndpointFiber endpoint ((endpoint).obj E₀)}
      {y : EndpointFiber endpoint ((endpoint).obj E₁)}
      (source : x.fst ⟶ y.fst) (target : E₀ ⟶ E₁),
      (source.vertexIso vertex).hom ≫ (shapeAlpha E₁ y).hom =
        (shapeAlpha E₀ x).hom ≫ (target.vertexIso vertex).hom →
      (endpoint).map source ≫ y.iso.hom = x.iso.hom ≫ (endpoint).map target := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x y source target square
  apply Core.hom_ext
  exact unretypeEndpointSquare
    (endpointAtShapeIso P Q same T edge side x.fst)
    (endpointAtShapeIso P Q same T edge side y.fst)
    (endpointAtShapeIso P Q same T edge side E₀)
    (endpointAtShapeIso P Q same T edge side E₁)
    (endpointAtShapeIso_comparison P Q same T edge side source)
    (endpointAtShapeIso_comparison P Q same T edge side target) square

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
