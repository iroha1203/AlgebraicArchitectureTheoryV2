import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve

/-! # Divisibility, zero rows and all integer solutions of Lemma 21.24

The data in both tests are computed once from the matrix. The leading
coordinates are ordinary integer quotients. The type of the suffix allows
zero free variables as well as a completely unconstrained column space.
-/

namespace SHIGURE.Smith

open Matrix
variable {m n : ℕ} (A : Mat ℤ m n) (b : Fin m → ℤ)

/-- Image membership in the original lattice, including every row past the rank. -/
theorem integer_exists_iff :
    let f := integerForm A
    (∃ x, A *ᵥ x = b) ↔
      (∀ i : Fin f.diag.rank, f.diag.entries i ∣ (f.change.left.val *ᵥ b) (i.castLE f.diag.rows)) ∧
      ∀ i : Fin m, f.diag.rank ≤ i.val → (f.change.left.val *ᵥ b) i = 0 :=
  ((integerForm A).exists_iff b).trans ((integerForm A).consistent_iff b)

/-- When the two tests pass, the quotient coordinates and the free suffix give all solutions. -/
theorem integer_all_solutions (h : (integerForm A).Consistent b) (x : Fin n → ℤ) :
    let f := integerForm A
    A *ᵥ x = b ↔ ∃ t : Fin (n - f.diag.rank) → ℤ,
      x = f.change.right.val *ᵥ assemble f.diag.cols
        (fun i => (f.change.left.val *ᵥ b) (i.castLE f.diag.rows) / f.diag.entries i) t :=
  ((integerForm A).solve_iff b x).trans (and_iff_right h)

end SHIGURE.Smith
