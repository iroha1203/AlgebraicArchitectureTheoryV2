import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators

/-! # The inhomogeneous public matching equation

Proposition 20.26, elimination on the parameters of the product.

## Implementation notes

The origin is a tuple of local solutions and may fail either comparison.
We therefore solve for the translated right-hand side. The same two-sided
reduction is used for a particular solution and all the homogeneous
directions, including the cases of a zero-dimensional domain or codomain.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith
universe u
variable {R : Type u} [CommRing R] {m n w q : ℕ}
variable (a : Fin n → R) (T : Mat R n m) (H : Mat R w n) (Q : Mat R q w)

/-- The public matching equation of Proposition 20.26 in the parameter
coordinates of the product of local solution sets. -/
theorem public_equation_iff (t : Fin m → R) :
    Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 ↔ (Q * H * T) *ᵥ t = -(Q *ᵥ (H *ᵥ a)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, add_comm, ← eq_neg_iff_add_eq_zero,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

variable [IsDomain R] [DecidableEq R] (s : Strategy R)

/-- Find a parameter of a publicly matching tuple or return no solution.
This is independent of actual gluing. -/
def solvePublic : Option (Fin m → R) :=
  (s.reduce (Q * H * T)).solve (-(Q *ᵥ (H *ᵥ a)))

/-- Generators of all translations of publicly matching parameters. -/
def publicDirections : Mat R m (m - (s.reduce (Q * H * T)).diag.rank) :=
  (s.reduce (Q * H * T)).kernelMatrix

/-- An inconsistent system rules out every public match of local solutions. -/
theorem solvePublic_none_iff :
    solvePublic a T H Q s = none ↔ ¬ ∃ t, Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 := by
  rw [solvePublic, Form.solve_none_iff]
  exact not_congr (exists_congr fun t => (public_equation_iff a T H Q t).symm)

/-- Every returned parameter satisfies the public comparison. -/
theorem solvePublic_some {t₀ : Fin m → R} (h : solvePublic a T H Q s = some t₀) :
    Q *ᵥ (H *ᵥ (a + T *ᵥ t₀)) = 0 :=
  (public_equation_iff a T H Q t₀).mpr ((s.reduce _).solve_some _ h)

/-- Proposition 20.26. The entire solution set of the public system is
obtained by adding the computed kernel directions to the returned point. -/
theorem solvePublic_all {t₀ : Fin m → R} (h : solvePublic a T H Q s = some t₀)
    (t : Fin m → R) :
    Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 ↔ ∃ z, t = t₀ + publicDirections T H Q s *ᵥ z := by
  rw [public_equation_iff]
  exact (s.reduce (Q * H * T)).affine_iff _ ((s.reduce _).solve_some _ h) t

omit [IsDomain R] in
/-- Effect on the actual differences of adding any combination of
the computed directions. -/
theorem difference_translate (t₀ : Fin m → R) (z) :
    H *ᵥ (a + T *ᵥ (t₀ + publicDirections T H Q s *ᵥ z)) =
      H *ᵥ (a + T *ᵥ t₀) + (H * T * publicDirections T H Q s) *ᵥ z := by
  rw [Matrix.mulVec_add T t₀, ← add_assoc, Matrix.mulVec_add H, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- The two tests of Proposition 20.26 are jointly necessary and sufficient
after a successful solve. Only public solvability has been established. -/
theorem all_actual_iff {t₀ : Fin m → R} (h : solvePublic a T H Q s = some t₀) :
    (∀ t, Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 → H *ᵥ (a + T *ᵥ t) = 0) ↔
      H *ᵥ (a + T *ᵥ t₀) = 0 ∧ H * T * publicDirections T H Q s = 0 := by
  constructor
  · intro ht
    have h₀ := ht t₀ (solvePublic_some a T H Q s h)
    refine ⟨h₀, Matrix.ext_iff_mulVec.mpr ?_⟩
    intro z
    have hz := ht _ ((solvePublic_all a T H Q s h _).mpr ⟨z, rfl⟩)
    rw [difference_translate, h₀, zero_add] at hz
    rw [hz, Matrix.zero_mulVec]
  · rintro ⟨h₀, hG⟩ t ht
    obtain ⟨z, rfl⟩ := (solvePublic_all a T H Q s h t).mp ht
    rw [difference_translate, h₀, hG, Matrix.zero_mulVec, zero_add]

end SHIGURE.LocalVisibility.Affine
