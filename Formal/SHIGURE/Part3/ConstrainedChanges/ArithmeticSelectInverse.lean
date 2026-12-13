import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectCandidate

/-! # Inverse entries on the selected affine charts

## Implementation notes

Use the original unit polynomial and equality on the actual coordinates.
Cancel the unit in the chart ring, even in the zero ring.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} (L : DiagramLaws P)
  (K : ∀ v, Set (L.Name v)) (d : OriginalExtraCoordinates P T)

local notation "M" => select L K

/-- Uniqueness lemma for Definition 8.5. Equal chart coordinates give the same unit polynomial
value, whose cancellation determines the inverse recorded after selection. -/
private theorem same_inverse {R : Type u} [CommRing R] [Algebra k R]
    {x : L.compile.RawData R} {y : (M).compile.RawData R}
    (e : y.coordinates = x.coordinates) (a : x.OriginalExtraWitness)
    (b : y.OriginalExtraWitness) (j : P.UnitName) : b.inverse j = a.inverse j := by
  apply (a.conditions.unit j).mul_right_cancel
  have h : b.inverse j * MvPolynomial.aeval y.coordinates (P.unitValue j) = 1 :=
    b.inverse_mul j
  rw [e] at h
  exact h.trans (a.inverse_mul j).symm

variable (X : MarkedAffineCandidate L.compile T) (w : X.Records (L.labels d))

/-- Read one inverse in the algebra of its original chart. -/
def chartInverse (r : X.U.I₀) (j : P.UnitName) : X.U.X r :=
  letI : Algebra k (X.U.X r) := (extraTestScalarMap (T := T) (X.U.f r)).toAlgebra
  (w r).val.inverse j

/-- Theorem 8.6. Selection gives the very same inverse scalar on every chart. -/
theorem selectRecords_inverse (r : X.U.I₀) (j : P.UnitName) :
    (M).chartInverse d (L.selectCandidate K X) (L.selectRecords K d X w) r j =
      L.chartInverse d X w r j := by
  letI : Algebra k (X.U.X r) := (extraTestScalarMap (T := T) (X.U.f r)).toAlgebra
  exact @same_inverse k _ P L K (X.U.X r) _ _ (X.D.core r).data ((L.selectCandidate K X).D.core r).data
    (L.selectCandidate_coordinates K X r) (w r).val ((L.selectRecords K d X w) r).val j

end SHIGURE.ConstrainedChanges.DiagramLaws
