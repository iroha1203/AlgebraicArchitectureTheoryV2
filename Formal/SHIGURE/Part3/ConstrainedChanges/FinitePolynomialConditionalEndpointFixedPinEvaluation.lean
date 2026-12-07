import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShape

/-! # Evaluation of a fixed named vector through the original endpoint identification -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (E : IndexedSemanticDiagram P (R := R))
  (K : Type u) [CommRing K] [Algebra R K]

local notation "vertex" => selectedVertex Q edge side
local notation "endpoint" => FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
/-- The original fixed-name vectors of the native diagram index. -/
private abbrev fixedPins :=
  (OriginalDiagramIndex.nativeData (R := R) T).fixed

variable (pin : (i : I) → ((fixedPins (R := R) P Q same T).labels K (selectedVertex Q edge side)).obj i)

/-- Read the actual fixed named vector through the whole external endpoint
identification. The result lies at the prescribed fixed native model. -/
def fixedEndpointPinValue :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    EndpointFiber endpoint ((endpoint).obj E) →
      PolynomialIndexedPoints.Points K (totalAtShape (P E.1) Q (same E.1) E.2 vertex) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x
  exact (PolynomialIndexedPoints.functor K).map
    (fixedEndpointAlphaAtShape P Q same T edge side E x).hom
    ((fixedPins (R := R) P Q same T).point x.fst.1 x.fst.2 K vertex (pin x.fst.1))

/-- All original comparison arrows preserve the readout when the fixed
vector labels are carried by the authored index action. The triangle
uses the whole original external identification. -/
theorem fixedEndpointPinValue_comparison
    (pin_natural : ∀ {i j : I} (f : i ⟶ j), ((fixedPins (R := R) P Q same T).labels K vertex).map f (pin i) = pin j) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    ∀ {x y : EndpointFiber endpoint ((endpoint).obj E)}, (x ⟶ y) →
      fixedEndpointPinValue P Q same T edge side E K pin x =
        fixedEndpointPinValue P Q same T edge side E K pin y := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  intro x y γ
  have preserved := γ.fst.fixed K vertex (pin x.fst.1)
  rw [pin_natural] at preserved
  have triangle := fixedEndpointAlphaAtShape_comparison P Q same T edge side E γ
  have mapped := congrArg (fun f => (PolynomialIndexedPoints.functor K).map f
    ((fixedPins (R := R) P Q same T).point x.fst.1 x.fst.2 K vertex (pin x.fst.1))) triangle
  dsimp only at mapped
  rw [Functor.map_comp, types_comp_apply, preserved] at mapped
  exact mapped.symm

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
