import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Square
import Formal.SHIGURE.Part5.Numbering.NumberDegree

/-! # The derivative and étaleness in Example 20.11

## Implementation notes

In the quadratic presentation the universal derivative is twice the
universal root. Transport both the derivative and the standard étale
calculation of Part V to the actual source torus. Finiteness does not
depend on the characteristic.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory AlgebraicGeometry Polynomial
open SHIGURE.Diagnostic.Numbering SHIGURE.FiniteRoot
universe u
variable (k : Type u) [Field k]

/-- In the source Laurent coordinates the derivative is exactly 2z. -/
theorem derivative :
    radicalLaurentEquiv k
      (aeval (AdjoinRoot.root (radical (parameter k))) (radical (parameter k)).derivative) =
      2 * parameter k := by
  rw [aeval_derivative_radical, map_mul, map_ofNat, radicalLaurentEquiv_root]

/-- Invertibility of 2z uses the characteristic assumption and the
invertible source coordinate separately. -/
theorem derivative_unit (h₂ : (2 : k) ≠ 0) : IsUnit (2 * parameter k) := by
  apply IsUnit.mul _ (parameter_unit k)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h₂).map LaurentPolynomial.C

/-- The affine square-root cover is étale on the entire punctured line. -/
theorem etale (h₂ : (2 : k) ≠ 0) : Etale (square k) := by
  have hu : IsUnit
      (aeval (AdjoinRoot.root (radical (parameter k))) (radical (parameter k)).derivative) := by
    apply (isUnit_map_iff (radicalLaurentEquiv k) _).mp
    rw [derivative]
    exact derivative_unit k h₂
  letI := etale_root_projection _ (radical_monic (parameter k)) hu
  rw [square, ← radicalLaurentIso_projection]
  infer_instance

/-- Finiteness follows from the monic degree-two presentation. -/
theorem finite : IsFinite (square k) := by
  letI := (radical_finite_surjective (parameter k)).1
  rw [square, ← radicalLaurentIso_projection]
  infer_instance

end SHIGURE.Query.Geometric
