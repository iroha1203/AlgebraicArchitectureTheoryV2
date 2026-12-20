import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Connection
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Local
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Test

/-! # The affine completion decision with counterexamples

Proposition 20.26, the combined procedure for fixed selected matrices.

## Implementation notes

All input matrices use ordinary finite coordinates. A strategy supplies
the scalar arithmetic and pivot reduction of Lemma 19.6 over a field
or Lemma 21.24 over the integers.
The left branch proves sufficiency for the actual reading functions.
The right branch contains the candidates or tuple in Construction 20.21,
including the data needed to exhibit a surviving failure after selecting
all readings. Linear orders specify the input table enumerations.
-/

namespace SHIGURE.LocalVisibility.Affine.Data

open Matrix Smith
universe r i d
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {I : Type i} [Fintype I] [LinearOrder I]
variable {E : Type d} [Fintype E] [LinearOrder E] (D : Data R I E) (s : Strategy R)
variable {b : I → ℕ} {q : E → ℕ}
variable (B : ∀ i, Mat R (b i) (D.n i)) (Q : ∀ d, Mat R (q d) (D.w d))

/-- Solve the local and public equations, returning a proof of faithfulness
or the reconstructed false match in the original patch coordinates. -/
def checkMatching : D.shared.Faithful D.F (D.u Q) ⊕' D.BadFamily Q :=
  match D.solvePatches s with
  | .inr i => .inl (D.faithful_of_empty i.property Q)
  | .inl a =>
    match checkParameters (D.packFamily a) (D.generators s) D.differenceMatrix
        (blocks D.w Q) s with
    | .inl h => .inl ((D.faithful_iff_parameters s Q a).mpr h)
    | .inr t => .inr ⟨D.reconstruct s a t.val,
        (D.reconstruct_published_iff s Q a t.val).mpr t.property.1,
        fun h => t.property.2 ((D.reconstruct_actual_iff s a t.val).mp h)⟩

/-- Proposition 20.26. Decide simultaneous visibility and faithfulness
for the selected matrices or exhibit one of the two kinds of failure. -/
def check :
    ((∀ i, Visible (D.r B i) (D.e i)) ∧ D.shared.Faithful D.F (D.u Q)) ⊕' D.Failure B Q :=
  match D.checkLocal s B with
  | .inr p => .inr (.inl p)
  | .inl h =>
    match D.checkMatching s Q with
    | .inr x => .inr (.inr x)
    | .inl hf => .inl ⟨h, hf⟩

/-- The Boolean decision in proof-carrying form, for the finite search of
Theorem 20.25. Both branches are justified by the output of the test. -/
def decision : Decidable ((∀ i, Visible (D.r B i) (D.e i)) ∧ D.shared.Faithful D.F (D.u Q)) :=
  match D.check s B Q with
  | .inl h => isTrue h
  | .inr x => isFalse (D.failure_not_sufficient B Q x)

/-- The procedure succeeds precisely for the sufficient public matrices. -/
theorem check_success_iff :
    (∃ h, D.check s B Q = .inl h) ↔
      (∀ i, Visible (D.r B i) (D.e i)) ∧ D.shared.Faithful D.F (D.u Q) := by
  constructor
  · exact fun ⟨h, _⟩ => h
  · intro h
    cases D.check s B Q with
    | inl h' => exact ⟨h', rfl⟩
    | inr x => exact (D.failure_not_sufficient B Q x h).elim

/-- Every insufficient choice returns a specific local pair or a
local solution family passing the public but failing the actual test. -/
theorem check_failure_iff :
    (∃ x, D.check s B Q = .inr x) ↔
      ¬ ((∀ i, Visible (D.r B i) (D.e i)) ∧ D.shared.Faithful D.F (D.u Q)) := by
  constructor
  · exact fun ⟨x, _⟩ => D.failure_not_sufficient B Q x
  · intro h
    cases D.check s B Q with
    | inl h' => exact (h h').elim
    | inr x => exact ⟨x, rfl⟩

end SHIGURE.LocalVisibility.Affine.Data
