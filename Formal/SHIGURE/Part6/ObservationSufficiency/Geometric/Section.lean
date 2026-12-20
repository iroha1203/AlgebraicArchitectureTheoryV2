import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Pullback

/-! # The regular choices on the square cover in Example 20.11

## Implementation notes

Classify sections on the cover itself via the Laurent ring of its
source. The diagonal gives the positive choice and the other section
is obtained by negating the source coordinate. The derivative unit
distinguishes the two regular choices in characteristic different from two.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k]

/-- All sections on the cover are given by the two possible signs of z. -/
def choices :
    Section (pullback.fst (square k) (square k)) ≃
      {z : LaurentPolynomial k // z = parameter k ∨ z = -parameter k} :=
  ((fiberEquiv (square k) (square k)).symm.trans
    (roots k (laurentSquare k) (square k) rfl)).trans <|
    Equiv.subtypeEquiv (Equiv.refl _) fun z => by
      rw [laurentSquare_parameter, sq_eq_sq_iff_eq_or_eq_neg]
      rfl

/-- The diagonal is the positive regular choice. -/
theorem choices_diagonal : (choices k (diagonal k)).val = parameter k :=
  (roots_apply k (laurentSquare k) (square k) rfl
    ((fiberEquiv _ _).symm (diagonal k))).trans (diagonal_coordinate k)

/-- The second regular choice over the same cover. -/
def negative : Section (pullback.fst (square k) (square k)) :=
  (choices k).symm ⟨-parameter k, .inr rfl⟩

/-- Negating the root gives the other coordinate. -/
theorem choices_negative : (choices k (negative k)).val = -parameter k :=
  congrArg Subtype.val ((choices k).apply_symm_apply _)

/-- In the étale case the two regular choices differ on the cover. -/
theorem distinct_choices (h₂ : (2 : k) ≠ 0) : diagonal k ≠ negative k := by
  intro h
  have e := choices_diagonal k
  rw [h, choices_negative] at e
  exact (derivative_unit k h₂).ne_zero (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e.symm)

end SHIGURE.Query.Geometric
