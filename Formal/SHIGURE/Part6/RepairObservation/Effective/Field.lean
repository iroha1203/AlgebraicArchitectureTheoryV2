import Formal.SHIGURE.Part6.RepairObservation.Effective.Anchor
import Formal.SHIGURE.Part6.RepairObservation.Effective.Basis
import Formal.SHIGURE.Part6.RepairObservation.Effective.Dual
import Formal.SHIGURE.Part6.RepairObservation.Effective.Output

/-! # The field joint solve and its dual evidence

Proposition 21.9, known rows, reference system and correction.

## Implementation notes

Solving the known rows and substituting their affine parametrization
is elimination in the joint system. The criteria below refer directly
to the original known rows and correction matrices. The ordered list
of selected observations uses only zero moduli. If a correction fails,
a particular dual obstruction is read from the saved transformation.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith
universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q l k : ℕ}
variable (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
variable (L : Mat K l n) (s : Fin l → K)

/-- After successful elimination of the known rows, the second failure
is exactly inconsistency of the joint system in Proposition 21.9. -/
theorem known_anchor_none_iff {P} (h : known D B b L s = some P) :
    P.anchor (fieldStrategy K) = none ↔
      ¬ ∃ v, L *ᵥ v = s ∧ ∃ x, D *ᵥ x - B *ᵥ v = b := by
  rw [P.anchor_none_iff, (known_some _ _ _ _ _ h).2.2.2.2,
    known_equation _ _ _ _ _ h]
  refine not_congr (exists_congr fun v => and_congr_right fun _ => ?_)
  change (∃ x, D *ᵥ x = b + B *ᵥ v) ↔ _
  exact exists_congr fun x => sub_eq_iff_eq_add.symm

/-- The returned pair is a solution of the original two equations. -/
theorem known_anchor_some {P} (h : known D B b L s = some P)
    {a} (ha : P.anchor (fieldStrategy K) = some a) :
    L *ᵥ a.1 = s ∧ D *ᵥ a.2 - B *ᵥ a.1 = b := by
  obtain ⟨hf, he⟩ := P.anchor_some _ ha
  rw [(known_some _ _ _ _ _ h).2.2.2.2] at hf
  rw [known_equation _ _ _ _ _ h] at he
  exact ⟨hf, sub_eq_iff_eq_add.mpr he⟩

/-- An empty known fiber yields a computable dual certificate for the known rows. -/
theorem known_dual (h : known D B b L s = none) :
    ∃ ψ, dual L s = some ψ ∧ ψ.comp L.mulVecLin = 0 ∧ ψ s ≠ 0 :=
  dual_of_failure L s (((fieldForm L).solve_none_iff _).mpr
    ((known_none_iff D B b L s).mp h))

namespace Data

variable (P : Data K n p q k)

/-- A failed numerical solve gives a dual certificate of the type used
in Theorem 21.3 for the actual input. -/
theorem correct_dual (v) (h : P.correct (fieldStrategy K) v = none) :
    ∃ ψ, dual P.D (P.target v) = some ψ ∧ ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs v) ≠ 0 :=
  dual_of_failure P.D (P.target v) h

variable {J : Type j} [LinearOrder J] (O : Rows K J n) (S : Finset J) (y : J → K)

/-- Failure with a consistent observation extracts the certificate for
the computed representative. -/
theorem output_dual {v} (hv : P.representative (fieldStrategy K) O S y = some v)
    (h : P.output (fieldStrategy K) O S y = none) :
    ∃ ψ, dual P.D (P.target v) = some ψ ∧ ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs v) ≠ 0 := by
  rw [output_eq_bind, hv] at h
  exact P.correct_dual v h

/-- Even an inconsistent reply vector comes with an effective dual
certificate in the lifted selected rows. -/
theorem representative_dual (h : P.representative (fieldStrategy K) O S y = none) :
    ∃ ψ, dual (P.system O S) (P.values O S y) = some ψ ∧
      ψ.comp (P.system O S).mulVecLin = 0 ∧ ψ (P.values O S y) ≠ 0 :=
  dual_of_failure _ _ (Option.map_eq_none_iff.mp h)

end Data
end SHIGURE.Correction.Effective
