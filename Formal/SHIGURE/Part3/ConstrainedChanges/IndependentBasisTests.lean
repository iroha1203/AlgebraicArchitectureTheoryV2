import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples

/-! # Coefficient readouts on the quadratic diagram's parameter sort

## Implementation notes

The coefficient map and the source basis stay fixed. The second target is
the original parameter sign change on the nonlinear model.
-/

namespace SHIGURE.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples
open PolynomialRealizations ActualModelExamples

/-- The identity coefficient map retains the full identity GL family. -/
theorem identity_basis_map :
    BasisMapRingFormula (RingHom.id ℤ) (1 : PolynomialBasisFamily ℤ (fun _ : SortName => 1)) 1 := by
  unfold BasisMapRingFormula
  rw [map_one]

/-- The inverse family agrees on all three sorts as well. -/
theorem identity_basis_inverse :
    BasisInverseFormula (RingHom.id ℤ) (1 : PolynomialBasisFamily ℤ (fun _ : SortName => 1)) 1 := by
  unfold BasisInverseFormula
  rw [inv_one, map_one]

/-- The original parameter entry reads one on both sides. -/
theorem identity_basis_entry :
    BasisEntryFormula (RingHom.id ℤ) (1 : PolynomialBasisFamily ℤ (fun _ : SortName => 1)) 1
      SortName.parameter 0 0 := rfl

/-- The actual invertible sign change replaces the parameter entry by minus one. -/
theorem parameterSign_not_basis_entry :
    ¬ BasisEntryFormula (RingHom.id ℤ) parameterSignBasis 1 SortName.parameter 0 0 := by
  change (-1 : ℤ) ≠ 1
  decide

/-- The changed parameter prevents equality of the full original basis families. -/
theorem parameterSign_not_basis_map :
    ¬ BasisMapRingFormula (RingHom.id ℤ) parameterSignBasis 1 := by
  intro h
  unfold BasisMapRingFormula at h
  rw [map_one] at h
  apply parameterSign_not_basis_entry
  simpa only [h] using identity_basis_entry

/-- The same sign discrepancy survives passing to the entire inverse family. -/
theorem parameterSign_not_basis_inverse :
    ¬ BasisInverseFormula (RingHom.id ℤ) parameterSignBasis 1 := by
  intro h
  unfold BasisInverseFormula at h
  rw [map_inv] at h
  exact parameterSign_not_basis_map (inv_injective h)

end SHIGURE.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples
