import Formal.SHIGURE.Part6.RepairObservation.Specialization.Counts

/-! # Example 21.14 over the affine scheme

## Implementation notes

Pass from the regular presentation to the actual residue field of each
prime. Both strata are inhabited even when the base field has only two
elements. The scalar t is fixed before the rule runs. The only counted
question evaluates the comparison at the prescribed state.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization
open SHIGURE.Query.Decision
variable (k : Type*) [Field k] (p : PrimeSpectrum (Base k))

/-- The adaptive decision and numerical costs on the actual field-valued
system, in that order. -/
def costs : ℕ∞ × ℕ∞ :=
  let φ := algebraMap (Base k) p.asIdeal.ResidueField
  (adaptiveCount (reply φ) (Decides φ), adaptiveCount (reply φ) (Corrects φ))

/-- At a point with zero structural parameter, the inputs zero and one
have identical replies and different actual repair status. -/
theorem collision (ht : scalar k p = 0) :
    let φ := algebraMap (Base k) p.asIdeal.ResidueField
    Nonempty (Repairs φ 0) ∧ ¬Nonempty (Repairs φ 1) ∧
      reply φ () 0 = 0 ∧ reply φ () 1 = 0 := by
  let φ := algebraMap (Base k) p.asIdeal.ResidueField
  change φ (parameter k) = 0 at ht
  exact ⟨⟨repairEquiv φ 0 ⟨0, fits_zero φ⟩⟩,
    fun ⟨a⟩ => one_impossible φ ht (nonempty_subtype.mp ⟨(repairEquiv φ 1).symm a⟩),
    (reply_eq φ () 0).trans (mul_zero _),
    (reply_eq φ () 1).trans ((mul_one _).trans ht)⟩

/-- Example 21.14 on the full exceptional locus. -/
theorem exceptional (ht : scalar k p = 0) : costs k p = (⊤, ⊤) :=
  Prod.ext (decision_zero _ ht) (numerical_zero _ ht)

/-- Example 21.14 on its complementary open. -/
theorem ordinary (ht : scalar k p ≠ 0) : costs k p = (0, 1) :=
  Prod.ext (decision_nonzero _ ht) (numerical_nonzero _ ht)

/-- The cost pair actually jumps on this finite-type affine base. -/
theorem specialization :
    costs k (generic k) = (0, 1) ∧ costs k (origin k) = (⊤, ⊤) :=
  ⟨ordinary k _ (generic_nonzero k), exceptional k _ (origin_zero k)⟩

end SHIGURE.Ariadne.Specialization
