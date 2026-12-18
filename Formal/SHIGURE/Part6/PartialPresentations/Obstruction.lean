import Formal.SHIGURE.Part6.IntegerSmithNormalForm.AffineSystems

/-! # A retained contradictory row for the second test of Theorem 18.3

The row index refers to the computed system U(CT)V, with right-hand
side U(d − Cx₀). It can thus be checked on the same data even after a
different selection of constraints has been tried.
-/

namespace SHIGURE.Observation

open Smith Matrix
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [DecidableEq R]
  {m n k : ℕ} (S : Smith.System R m n k) (D : Strategy R)

/-- The two possible failure witnesses in Lemma 21.24 and its field specialization. -/
inductive Obstruction
  | residue (i : Fin (S.form D).diag.rank)
      (bad : ¬ (S.form D).diag.entries i ∣ (S.form D).rhs S.rhs (i.castLE (S.form D).diag.rows))
  | zeroRow (i : Fin m) (past : (S.form D).diag.rank ≤ i.val)
      (bad : (S.form D).rhs S.rhs i ≠ 0)

/-- Each contradictory row rules out every original point. -/
theorem Obstruction.impossible {S : Smith.System R m n k} {D : Strategy R}
    (e : Obstruction S D) : ¬ ∃ x, S.Admits x := by
  rw [S.exists_iff D]
  intro h
  cases e with
  | residue i bad => exact bad (h.1 i)
  | zeroRow i past bad => exact bad (h.2 i past)

/-- Find an actual offending index when the affine solver returns no point. -/
def obstructionOf (h : S.solve D = none) : Obstruction S D :=
  let f := S.form D
  letI : DecidableRel (fun x y : R => x ∣ y) := D.toArithmetic.divides
  match scan (fun i : Fin f.diag.rank =>
      f.diag.entries i ∣ f.rhs S.rhs (i.castLE f.diag.rows)) with
  | .inr i => .residue i.val i.property
  | .inl hd =>
    match scan (fun i : Fin m => f.diag.rank ≤ i.val → f.rhs S.rhs i = 0) with
    | .inr i =>
      have bad := Classical.not_imp.mp i.property
      .zeroRow i.val bad.1 bad.2
    | .inl hz => ((S.solve_none_iff D).mp h ((S.exists_iff D).mpr ⟨hd, hz⟩)).elim

end SHIGURE.Observation
