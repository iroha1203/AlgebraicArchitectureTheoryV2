import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRealizedAtlasReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAtlasWitness

/-! # Remembering prescribed values and unit variables under chart evaluation

## Implementation notes

Definition 8.5 tests the actual framed native coefficients. Its
extra conditions have propositional content. We use PLift to index a
dependent family by that proof while the syntactic side retains each
inverse as an element of the coefficient ring.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (fixed : IndependentMarkedDiagram.OriginalExtraCoordinates P T)

/-- The candidate supplies actual inverse entries and satisfies each
prescribed coordinate equation in the chart ring. -/
abbrev ExplicitAffineAtlas.prescribedRecord (D : ExplicitAffineAtlas P U) (r : U.I₀) :=
  { _w : D.chartWitness (T := T) r //
    ∀ i (h : i ∈ fixed.labels), (D.core r).data.coordinates i =
      (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom (fixed.value ⟨i, h⟩)) }

/-- Test the prescribed scalar values, equations and units directly on
the independent native data without any chosen inverse. -/
abbrev FramedNativeAtlas.prescribedConditions (D : FramedNativeAtlas P (affineAtlasCover U)) (r : U.I₀) :=
  letI : Algebra k (U.X r) := (IndependentMarkedDiagram.extraTestScalarMap (T := T) (U.f r)).toAlgebra
  let x := PolynomialCandidateFullObject.rawData P (D.model r) (D.edge r) (D.frame r) (D.param r)
  PLift ((∀ i (h : i ∈ fixed.labels), x.coordinates i =
    (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom (fixed.value ⟨i, h⟩))) ∧
    x.OriginalExtraConditions)

/-- The inverse variables in the chart are uniquely determined by the
native unit tests on its evaluation. -/
def ExplicitAffineAtlas.prescribedRecordEquiv (D : ExplicitAffineAtlas P U) (r : U.I₀) :
    D.prescribedRecord fixed r ≃ D.toFramedNative.prescribedConditions fixed r := by
  letI : Algebra k (U.X r) := (IndependentMarkedDiagram.extraTestScalarMap (T := T) (U.f r)).toAlgebra
  unfold FramedNativeAtlas.prescribedConditions
  rw [D.toFramedNative_readout r]
  exact {
    toFun := fun w => ⟨w.property, w.val.conditions⟩
    invFun := fun h => ⟨h.down.2.toWitness, h.down.1⟩
    left_inv := fun w => Subtype.ext (D.chartWitness_unique (T := T) r _ _)
    right_inv := fun _ => Subsingleton.elim _ _
  }

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
