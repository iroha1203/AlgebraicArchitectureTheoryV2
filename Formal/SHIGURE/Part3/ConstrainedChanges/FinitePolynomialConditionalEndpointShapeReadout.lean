import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineConsumer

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

/-- The original selected endpoint is the literal corresponding common-shape
vertex of the same independent original diagram. -/
def endpointAtShapeIso (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ((endpoint).obj D).of ≅ totalAtShape (P D.1) Q (same D.1) D.2 vertex := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  cases side <;> exact Iso.refl _

/-- The literal endpoint comparison and its common-shape presentation
form the original comparison square on both ends. -/
theorem endpointAtShapeIso_comparison :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {D E : IndexedSemanticDiagram P (R := R)} (γ : D ⟶ E),
      ((endpoint).map γ).iso.hom ≫ (endpointAtShapeIso P Q same T edge side E).hom =
        (endpointAtShapeIso P Q same T edge side D).hom ≫ (γ.vertexIso vertex).hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro D E γ
  let v := selectedVertex Q edge side
  cases side
  all_goals
    change (γ.vertexIso v).hom ≫ 𝟙 _ = 𝟙 _ ≫ (γ.vertexIso v).hom
    rw [Category.comp_id, Category.id_comp]

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
