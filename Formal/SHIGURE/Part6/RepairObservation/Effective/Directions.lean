import Formal.SHIGURE.Part6.RepairObservation.Effective.System
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators

/-! # All directions invisible to the chosen questions

Proposition 21.9 and Theorem 21.25, kernel computation.

## Implementation notes

Every hidden direction has a parameter and auxiliary variables which
solve the homogeneous system. Conversely all homogeneous solutions
yield such directions. Projecting the computed kernel matrix supplies
generators even when this projection is far from injective.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith LocalVisibility.Affine
universe r j
variable {R : Type r} [CommRing R] {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n) (S : Finset J)

/-- The homogeneous augmented system describes precisely the hidden input module. -/
theorem hidden_iff_lift (σ : Strategy R) (u : Fin n → R) :
    P.Hidden O S u ↔
      ∃ x, P.system O S *ᵥ x = 0 ∧ P.project S.card *ᵥ x = u := by
  constructor
  · rintro ⟨hu, hs⟩
    obtain ⟨z, rfl⟩ := (P.mem_N_iff _).mp hu
    obtain ⟨w, hw⟩ := (O.silent_slack_iff S σ _).mp hs
    refine ⟨Fin.append z w, ?_, ?_⟩
    · rw [system_mulVec, headRows_append, tailRows_append, hw]
    · rw [project_mulVec, headRows_append]
  · rintro ⟨x, hx, rfl⟩
    rw [project_mulVec]
    exact ⟨(P.mem_N_iff _).mpr ⟨_, rfl⟩, (O.silent_slack_iff S σ _).mpr
      ⟨tailRows x, (P.system_mulVec O S x).symm.trans hx⟩⟩

variable [IsDomain R] [DecidableEq R]

/-- Matrix of actual hidden input generators, with all slack coordinates removed. -/
def generators : Mat R n (k + S.card - (σ.reduce (P.system O S)).diag.rank) :=
  P.project S.card * (σ.reduce (P.system O S)).kernelMatrix

/-- Every hidden vector and only such a vector is a linear combination
of the computed generators. -/
theorem hidden_iff_generated (u : Fin n → R) :
    P.Hidden O S u ↔ ∃ t, P.generators σ O S *ᵥ t = u := by
  rw [P.hidden_iff_lift O S σ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := ((σ.reduce (P.system O S)).kernelMatrix_iff _).mp hx
    exact ⟨t, (Matrix.mulVec_mulVec _ _ _).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(σ.reduce (P.system O S)).kernelMatrix *ᵥ t, ?_, Matrix.mulVec_mulVec _ _ _⟩
    exact ((σ.reduce (P.system O S)).kernelMatrix_iff _).mpr ⟨t, rfl⟩

/-- Any returned column is itself an admissible hidden direction. -/
theorem hidden_col (i) : P.Hidden O S ((P.generators σ O S).col i) :=
  (P.hidden_iff_generated σ O S _).mpr ⟨Pi.single i 1, Matrix.mulVec_single_one _ _⟩

end SHIGURE.Correction.Effective.Data
