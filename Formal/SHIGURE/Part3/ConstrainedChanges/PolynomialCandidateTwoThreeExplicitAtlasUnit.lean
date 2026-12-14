import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasWithUnits
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitWitness
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeMarkedAtlasCore

/-! # A nonempty original unit declaration on the authored D(2) and D(3) charts -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry MvPolynomial PolynomialRealizations.SheafPolynomialQuadraticExamples
open SemanticChanges SemanticChanges.CompletionCandidates
open AtlasExample (charts)

/-- Choose the identity loop whose shared parameter matrix supplies the Definition 8.5 unit
coordinate. -/
private abbrev generator : spec.shape.Edge := ⟨(), (), ()⟩
/-- Select the only diagonal entry of the shared parameter matrix for the Definition 8.5 inverse
equation. -/
private abbrev diagonal : spec.Coordinate := .inr (.inl ⟨generator, .parameter, 0, 0⟩)
/-- Require the shared identity entry itself to be invertible for the positive Definition 8.5 chart
example. -/
private def unitPolynomial (_ : Unit) : MvPolynomial spec.Coordinate ℤ := X diagonal

/-- The sole declared extra unit is a literal entry of the original
shared generator matrix over the same nonlinear diagram. -/
abbrev authoredUnitSpec : PolynomialDiagramSpec ℤ := spec.withUnitFamily Unit unitPolynomial

/-- The two actual authored affine charts retain their original local
models, matrix arrays and frames when the shared unit is specified. -/
noncomputable def authoredUnitAtlas : ExplicitAffineAtlas authoredUnitSpec charts :=
  (atlas false false).withUnitFamily Unit unitPolynomial

/-- The actual stored shared-matrix equation makes the original unit
polynomial read one on both authored charts. -/
theorem authoredUnitAtlas_value (r : charts.I₀) :
    authoredUnitAtlas.chartUnitValue (T := integral) r () = 1 := by
  letI : Algebra ℤ (charts.X r) := (IndependentMarkedDiagram.extraTestScalarMap (T := integral) (charts.f r)).toAlgebra
  change aeval ((authoredUnitAtlas.core r).data).coordinates (X diagonal) = 1
  rw [aeval_X]
  have entry := (authoredUnitAtlas.core r).shared generator .parameter (Set.mem_singleton _) (0 : Fin 1) (0 : Fin 1)
  change ((authoredUnitAtlas.core r).data).matrices generator .parameter (0 : Fin 1) (0 : Fin 1) = 1 at entry
  exact entry

/-- Each actual chart stores the inverse of its own original unit entry. -/
noncomputable def authoredUnitAtlas_witness (r : charts.I₀) : authoredUnitAtlas.ChartExtraWitness (T := integral) r := by
  letI : Algebra ℤ (charts.X r) := (IndependentMarkedDiagram.extraTestScalarMap (T := integral) (charts.f r)).toAlgebra
  exact {
    equation := fun i => nomatch i
    inverse := fun _ => 1
    inverse_mul := fun i => by
      cases i
      change 1 * authoredUnitAtlas.chartUnitValue (T := integral) r () = 1
      rw [one_mul, authoredUnitAtlas_value] }

/-- A zero inverse is rejected for the same original positive unit
entry on the actual D(3) chart. -/
theorem authoredUnitAtlas_rejects_zero_inverse :
    ¬ ∃ witness : authoredUnitAtlas.ChartExtraWitness (T := integral) (1 : Fin 2), authoredUnitAtlas.chartInverse (T := integral) witness () = 0 := by
  rintro ⟨witness, wrong⟩
  letI : Algebra ℤ (charts.X (1 : Fin 2)) :=
    (IndependentMarkedDiagram.extraTestScalarMap (T := integral) (charts.f (1 : Fin 2))).toAlgebra
  have bad := witness.inverse_mul ()
  change authoredUnitAtlas.chartInverse (T := integral) witness () * authoredUnitAtlas.chartUnitValue (T := integral) (1 : Fin 2) () = 1 at bad
  rw [wrong, zero_mul] at bad
  change (0 : Localization.Away (3 : ℤ)) = 1 at bad
  have injective := IsLocalization.injective (Localization.Away (3 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show (3 : ℤ) ≠ 0 by decide))
  exact (show (0 : ℤ) ≠ 1 by decide) (injective (by simpa only [map_zero, map_one] using bad))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
