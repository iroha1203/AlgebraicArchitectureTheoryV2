import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAuthoredRectangularRingFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentPinIsoValue

/-! # Affine coordinate-ring points over the same original signed pin -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open PolynomialCandidateIndexedExecution ActualModelExamples SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- Use each chart's global sections as the target ring of the coordinate-ring points in Corollary
8.9. -/
private abbrev chartSections (i : Fin 2) := Γ(localCover.X i, ⊤)

/-- Require the unique probe coordinate to be invertible in the signed pin chart of Corollary 8.9.
-/
private abbrev chartUnitPolynomial (i : Fin 2) (_ : Fin 1) :
    MvPolynomial (Fin 1) (chartSections i) :=
  MvPolynomial.X (0 : Fin 1)

/-- Use the free line and state frame with a single unit condition to decode affine points over the
original pin in Corollary 8.9. -/
private abbrev chartRingPoints (i : Fin 2) :=
  authoredRectangularAffineRingPointEquiv
    (Iso.refl (Marked.freeModuleSheaf (localCover.X i) 1)) (chartStateFrame i)
    (chartProbeForward i SortName.state) (chartProbeReverse i SortName.state)
    (Int.castRingHom (chartSections i)) (fun _ : Fin 1 => twoThreeEndpointProbePolynomial)
    (fun j : Fin 0 => Fin.elim0 j) (chartUnitPolynomial i)

/-- A point of the actual coordinate ring lies over the given transported
original pin, including both of its arrows. -/
abbrev chartRingPointOverOriginal (i : Fin 2) : Prop :=
  ∃ x, ((chartRingPoints i) x).val = chartTransportedPinIso i

/-- The finite equation-and-unit locus reads exactly the probe of the actual
gated native endpoint, via the same whole transported original pin. -/
theorem chartRingPointOverOriginal_iff_unit (i : Fin 2) :
    chartRingPointOverOriginal i ↔ IsUnit ((chartGatedObservation i).obj (chartGatedEndpoint i)).as := by
  let source := Iso.refl (Marked.freeModuleSheaf (localCover.X i) 1)
  let target := chartStateFrame i
  let p : Fin 1 → MvPolynomial (Unit ⊕ Unit) ℤ := fun _ => twoThreeEndpointProbePolynomial
  let equations : Fin 0 → MvPolynomial (Fin 1) (chartSections i) := Fin.elim0
  refine (authoredRectangularAffineRingPoint_exists_over source target
    (chartProbeForward i SortName.state) (chartProbeReverse i SortName.state)
    (Int.castRingHom (chartSections i)) p equations (chartUnitPolynomial i)
    (chartTransportedPinIso i)).trans ?_
  constructor
  · intro h
    have unit := h.2 0
    rw [chartUnitPolynomial, MvPolynomial.aeval_X] at unit
    exact (chartTransportedPinIso_native_value i) ▸ unit
  · intro unit
    refine ⟨fun j => Fin.elim0 j, fun j => ?_⟩
    rw [chartUnitPolynomial, MvPolynomial.aeval_X]
    exact (chartTransportedPinIso_native_value i).symm ▸ unit

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
