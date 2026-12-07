import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointRetyping

/-! # The literal common-shape vertex of an original fixed endpoint -/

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

/-- Read the actual original endpoint identification in common-shape
presentations at both endpoints. -/
def fixedEndpointAlphaAtShape (E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    (x : EndpointFiber endpoint ((endpoint).obj E)) →
      totalAtShape (P x.fst.1) Q (same x.fst.1) x.fst.2 vertex ≅
        totalAtShape (P E.1) Q (same E.1) E.2 vertex := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x
  exact (endpointAtShapeIso P Q same T edge side x.fst).symm ≪≫
    x.iso.hom.iso ≪≫ endpointAtShapeIso P Q same T edge side E

/-- An original endpoint comparison gives its same original native triangle
in common-shape presentations. -/
theorem fixedEndpointAlphaAtShape_comparison (E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {x y : EndpointFiber endpoint ((endpoint).obj E)} (γ : x ⟶ y),
      (γ.fst.vertexIso vertex).hom ≫
        (fixedEndpointAlphaAtShape P Q same T edge side E y).hom =
          (fixedEndpointAlphaAtShape P Q same T edge side E x).hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x y γ
  exact retypeEndpointTriangle
    (endpointAtShapeIso P Q same T edge side x.fst)
    (endpointAtShapeIso P Q same T edge side y.fst)
    (endpointAtShapeIso P Q same T edge side E)
    (endpointAtShapeIso_comparison P Q same T edge side γ.fst)
    (coreEndpointTriangle (endpointFiber_hom_condition endpoint ((endpoint).obj E) γ))

/-- Put the original common-shape identification back at the literal
source and fixed vertex of the original endpoint functor. -/
def endpointIsoOfShape (D E : IndexedSemanticDiagram P (R := R))
    (α : totalAtShape (P D.1) Q (same D.1) D.2 vertex ≅
      totalAtShape (P E.1) Q (same E.1) E.2 vertex) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    (endpoint).obj D ≅ (endpoint).obj E := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact Core.isoMk (endpointAtShapeIso P Q same T edge side D ≪≫ α ≪≫
    (endpointAtShapeIso P Q same T edge side E).symm)

/-- The native triangle in common-shape presentations satisfies the
comparison equation of the actual original endpoint functor. -/
theorem endpointIsoOfShape_comparison (E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {X Y : IndexedSemanticDiagram P (R := R)} (γ : X ⟶ Y)
      (αX : totalAtShape (P X.1) Q (same X.1) X.2 vertex ≅
        totalAtShape (P E.1) Q (same E.1) E.2 vertex)
      (αY : totalAtShape (P Y.1) Q (same Y.1) Y.2 vertex ≅
        totalAtShape (P E.1) Q (same E.1) E.2 vertex),
      (γ.vertexIso vertex).hom ≫ αY.hom = αX.hom →
        (endpoint).map γ ≫ (endpointIsoOfShape P Q same T edge side Y E αY).hom =
          (endpointIsoOfShape P Q same T edge side X E αX).hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro X Y γ αX αY triangle
  apply Core.hom_ext
  exact unretypeEndpointTriangle
    (endpointAtShapeIso P Q same T edge side X)
    (endpointAtShapeIso P Q same T edge side Y)
    (endpointAtShapeIso P Q same T edge side E)
    (endpointAtShapeIso_comparison P Q same T edge side γ) triangle

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
