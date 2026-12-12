import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateScalarFppf
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraWitnessUniqueness

/-!
# Descent of the inverse variables over one original readout

## Implementation notes

In the last step of Theorem 8.6 the local records in a common frame
lie over the restrictions of the same original coordinates. Use the
whole family of such records as the target of restriction. Asking for
a further gluing proof would obscure that the inverse on every overlap
is forced by the polynomial value. A change of frame is handled separately
because it can change that value.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- On any actual test, validity of the complete extra locus is detected
by an actual fppf cover. All coordinates are restricted in the same test
frame, as obtained by allowed comparison on the overlap when necessary. -/
theorem originalExtraConditions_of_fppf (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left)
    (x : P.RawData Γ(T.left, ⊤))
    (h : ∀ j : cover.I₀,
      letI := SHIGURE.globalSectionsAlgebra T
      letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover j)
      (x.mapCoefficients (SHIGURE.globalSectionsMap (PolynomialEvaluationChart.coverTestMap T cover j))).OriginalExtraConditions) :
    letI := SHIGURE.globalSectionsAlgebra T
    x.OriginalExtraConditions := by
  letI := SHIGURE.globalSectionsAlgebra T
  constructor
  · intro i
    apply PolynomialEvaluationChart.section_zero_of_fppf T cover
    intro j
    letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover j)
    let f := SHIGURE.globalSectionsMap (PolynomialEvaluationChart.coverTestMap T cover j)
    change f (aeval x.coordinates (P.extraEquation i)) = 0
    rw [← x.mapCoefficients_aeval]
    exact (h j).equation i
  · intro i
    apply PolynomialEvaluationChart.section_unit_of_fppf T cover
    intro j
    letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover j)
    let f := SHIGURE.globalSectionsMap (PolynomialEvaluationChart.coverTestMap T cover j)
    change IsUnit (f (aeval x.coordinates (P.unitValue i)))
    rw [← x.mapCoefficients_aeval]
    exact (h j).unit i

/-- Effective fppf reflection returns each actual extra equation and
constructs the unique inverse of each unit reading on the test. -/
def originalExtraWitnessOfFppf (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left)
    (x : P.RawData Γ(T.left, ⊤))
    (h : ∀ j : cover.I₀,
      letI := SHIGURE.globalSectionsAlgebra T
      letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover j)
      (x.mapCoefficients (SHIGURE.globalSectionsMap (PolynomialEvaluationChart.coverTestMap T cover j))).OriginalExtraConditions) :
    letI := SHIGURE.globalSectionsAlgebra T
    x.OriginalExtraWitness := by
  letI := SHIGURE.globalSectionsAlgebra T
  exact PolynomialDiagramSpec.RawData.OriginalExtraConditions.toWitness
    (originalExtraConditions_of_fppf P T cover x h)

section

open PolynomialEvaluationChart

variable {P : PolynomialDiagramSpec k}
    (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left) (x : P.RawData Γ(T.left, ⊤))

/-- Restrict all inverse variables entrywise along an arbitrary fppf cover.
The inverse of this map reconstructs the equations and units by reflection. -/
def originalExtraWitnessFppfEquiv :
    letI := SHIGURE.globalSectionsAlgebra T
    x.OriginalExtraWitness ≃ (∀ j : cover.I₀,
      letI := SHIGURE.globalSectionsAlgebra (coverTest T cover j)
      (x.mapCoefficients (SHIGURE.globalSectionsMap (coverTestMap T cover j))).OriginalExtraWitness) := by
  letI := SHIGURE.globalSectionsAlgebra T
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w j
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover j)
    exact w.mapCoefficients (SHIGURE.globalSectionsMap (coverTestMap T cover j))
  · intro w
    apply originalExtraWitnessOfFppf P T cover x
    intro j
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover j)
    exact (w j).conditions
  · intro w
    exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique _ _
  · intro w
    funext j
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover j)
    exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique _ _

/-- Restriction in Theorem 8.6 uses the original map of sections for every
inverse variable, without a new local choice of inverse. -/
theorem originalExtraWitnessFppfEquiv_inverse (j : cover.I₀) (i : P.UnitName) :
    letI := SHIGURE.globalSectionsAlgebra T
    letI := SHIGURE.globalSectionsAlgebra (coverTest T cover j)
    ∀ w : x.OriginalExtraWitness, (originalExtraWitnessFppfEquiv T cover x w j).inverse i =
      (cover.f j).appTop.hom (w.inverse i) := by
  intro w
  rfl

end

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
