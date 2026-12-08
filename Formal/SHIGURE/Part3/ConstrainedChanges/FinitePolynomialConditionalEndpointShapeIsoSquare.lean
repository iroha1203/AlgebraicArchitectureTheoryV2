import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeComparison

/-! # Transport a whole identification square to the selected endpoint -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

/-- Read the forward arrows before instantiating the native endpoint models. -/
private theorem endpointSquare_hom {M : Type*} [Category M] {X X' Y Y' : M}
    {left : X ≅ Y} {right : X' ≅ Y'} {source : X ≅ X'} {fixed : Y ≅ Y'}
    (square : left ≪≫ fixed = source ≪≫ right) :
    source.hom ≫ right.hom = left.hom ≫ fixed.hom :=
  (congrArg Iso.hom square).symm

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "endpoint" => FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
local notation "vertex" => selectedVertex Q edge side
local notation "shapeAlpha" => fixedEndpointAlphaAtShape P Q same T edge side

/-- The selected endpoint comparison preserves the square on whole native
identifications, including the comparison at the fixed diagram. -/
theorem fixedEndpointAlphaAtShape_isoSquare (E₀ E₁ : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {x : EndpointFiber endpoint ((endpoint).obj E₀)}
      {y : EndpointFiber endpoint ((endpoint).obj E₁)}
      (source : x.fst ⟶ y.fst) (target : E₀ ⟶ E₁),
      shapeAlpha E₀ x ≪≫ target.vertexIso vertex =
        source.vertexIso vertex ≪≫ shapeAlpha E₁ y →
      (endpoint).map source ≫ y.iso.hom = x.iso.hom ≫ (endpoint).map target := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x y source target square
  exact fixedEndpointAlphaAtShape_square P Q same T edge side E₀ E₁ (x := x) (y := y) source target
    (endpointSquare_hom (left := shapeAlpha E₀ x) (right := shapeAlpha E₁ y)
      (source := source.vertexIso vertex) (fixed := target.vertexIso vertex) square)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
