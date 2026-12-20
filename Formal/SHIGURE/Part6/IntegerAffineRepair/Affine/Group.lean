import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Data

/-! # The two integral kernel conditions

Theorem 21.23. An observation is any homomorphism to an abelian group.
In particular, the target may have torsion or be infinitely generated.

## Implementation notes

Use the canonical integer module on the observation group to compare
(21.15) directly with the affine kernel theorems. State the result for
additive subgroups and images, so the first test uses the integral
image even if a nonzero multiple of the same vector is in that image.
The observation decoders have domain the image of the actual translate.
-/

namespace SHIGURE.Correction.Integral.Data

open Query Matrix
variable {n p q : ℕ} (P : Data n p q)
  {G : Type*} [AddCommGroup G] (O : (Fin n → ℤ) →+ G)
  {x : P.F} (sol : P.E.Solvable x.val)

/-- API for (21.15). Killing directions by the cokernel projection
means that each of their images admits an integer preimage under D. -/
theorem image_le_iff (M : AddSubgroup (Fin n → ℤ)) :
    M.map P.B.mulVecLin.toAddMonoidHom ≤ P.D.mulVecLin.toAddMonoidHom.range ↔
      M.toIntSubmodule ≤ P.E.direction.ker := by
  rw [AddSubgroup.map_le_iff_le_comap]
  exact ⟨fun h t ht => (P.E.direction_eq_zero t).mpr (h ht),
    fun h t ht => (P.E.direction_eq_zero t).mp (h ht)⟩

include sol in
/-- Theorem 21.23, first equivalence of (21.15). One feasible point of
the translate suffices to force integer image containment. -/
theorem decision_iff :
    Selects (fun v : P.F => O v.val) (fun v => P.E.Decision v.val) ↔
      (P.N ⊓ O.ker).map P.B.mulVecLin.toAddMonoidHom ≤
        P.D.mulVecLin.toAddMonoidHom.range := by
  rw [P.image_le_iff]
  exact P.E.decision_kernel P.shape O.toIntLinearMap sol

include sol in
/-- Theorem 21.23, second equivalence of (21.15). A common numerical
answer must solve the equation with the original right hand side. -/
theorem numerical_iff :
    Selects (fun v : P.F => O v.val) (fun v => P.E.Valid v.val) ↔
      P.N ⊓ O.ker ≤ P.B.mulVecLin.toAddMonoidHom.ker :=
  P.E.numerical_kernel P.shape O.toIntLinearMap sol

include sol in
/-- The test pair in Theorem 21.23. For every hidden displacement the
other input is feasible precisely when its increment lies in the
integer image, and a common answer exists precisely for zero increment. -/
theorem hidden_pair (t : Fin n → ℤ) (ht : t ∈ P.N ⊓ O.ker) :
    ∃ y : P.F, y.val = x.val + t ∧ O x.val = O y.val ∧
      (P.E.Solvable y.val ↔ ∃ a, P.D *ᵥ a = P.B *ᵥ t) ∧
      ((∃ z, P.E.Valid x.val z ∧ P.E.Valid y.val z) ↔ P.B *ᵥ t = 0) := by
  obtain ⟨hy, e⟩ := Correction.shift P.shape O.toIntLinearMap x (n := t) ht
  refine ⟨⟨_, hy⟩, rfl, e, ?_, ?_⟩
  · exact (P.E.solvable_iff _).trans
      ((congrArg (· = 0) (P.E.obstruction_at sol t)).to_iff.trans (P.E.direction_eq_zero t))
  · constructor
    · rintro ⟨z, hz, hz'⟩
      have h := P.E.rhs_eq_of_valid sol hz hz'
      change P.E.rhs x.val = P.E.rhs (x.val + t) at h
      rw [rhs_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    · intro h
      have he : P.E.rhs (x.val + t) = P.E.rhs x.val := by
        rw [rhs_add, show P.E.B t = 0 from h, add_zero]
      obtain ⟨a, ha⟩ := sol
      exact ⟨some a, ha, (P.E.valid_congr he _).mpr ha⟩

end SHIGURE.Correction.Integral.Data
