import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve

/-! # Uniqueness of an affine solution (Theorem 18.18)

## Implementation notes

The Smith form used for the lifting test in Theorem 18.18 also counts the
free coordinates. Testing that count avoids enumerating parameter vectors,
which can form an infinite family even for a finite matrix. The injectivity
of `Form.solution` makes any free coordinate a witness against uniqueness.
-/

namespace SHIGURE.Smith.Form

open Matrix
universe u
variable {R : Type u} [CommRing R] [IsDomain R] {m n : ℕ} {D : Arithmetic R}
  {A : Mat R m n} (f : Form D A) (b : Fin m → R)

/-- Uniqueness criterion for the finite systems of Theorem 18.18.
The domain assumption gives the Smith parametrization and distinct
scalars to place in any free coordinate. -/
theorem existsUnique_iff :
    (∃! x, A *ᵥ x = b) ↔ f.Consistent b ∧ n - f.diag.rank = 0 := by
  constructor
  · intro h
    have hc := (f.exists_iff b).mp h.exists
    refine ⟨hc, Nat.eq_zero_of_not_pos fun hp => ?_⟩
    have e := f.solution_injective b
      (h.unique (f.solution_spec b hc 0) (f.solution_spec b hc 1))
    exact zero_ne_one (congrFun e ⟨0, hp⟩)
  · rintro ⟨hc, hr⟩
    refine ⟨f.solution b 0, f.solution_spec b hc 0, fun x hx => ?_⟩
    obtain ⟨t, rfl⟩ := ((f.solve_iff b x).mp hx).2
    haveI : IsEmpty (Fin (n - f.diag.rank)) := by rw [hr]; infer_instance
    exact congrArg (f.solution b) (Subsingleton.elim t 0)

/-- Decide unique existence in Theorem 18.18 using the computed Smith form.
Effective equality supplies the zero-row tests in `decideConsistent`. -/
def decideUnique [DecidableEq R] : Decidable (∃! x, A *ᵥ x = b) :=
  letI := f.decideConsistent b
  decidable_of_iff _ (f.existsUnique_iff b).symm

end SHIGURE.Smith.Form
