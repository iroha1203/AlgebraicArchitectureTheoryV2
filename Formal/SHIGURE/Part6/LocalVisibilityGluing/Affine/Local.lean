import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Witness
import Formal.SHIGURE.Part6.LocalVisibilityGluing.RowCriterion
import Mathlib.Data.Finset.Sort

/-! # Testing visibility on all affine candidates

Proposition 20.26, local step.

## Implementation notes

The scan tests kernels before imposing any local constraints. A failing
column is returned in the original coordinates, starting at the origin
of the candidate set. In particular no solution to any Law equation is
needed to witness the failure.
-/

namespace SHIGURE.LocalVisibility.Affine.Data

open Matrix Smith
universe r i d
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {I : Type i} {E : Type d} (D : Data R I E) (s : Strategy R)
variable {b : I → ℕ} (B : ∀ i, Mat R (b i) (D.n i))

/-- Look for an invisible direction with a nonzero change of evaluation. -/
def localViolation (i : I) : Option (Fin (D.m i) → R) :=
  kernelViolation s (B i * (D.system i).generators) (D.system i).matrix

/-- The scan applies Theorem 20.19 on exactly the candidate space of this patch. -/
theorem localViolation_none_iff (i : I) :
    D.localViolation s B i = none ↔ Visible (D.r B i) (D.e i) :=
  kernelViolation_none_iff_visible s (D.system i).origin (D.system i).generators
    (B i) (D.system i).constraints (D.system i).target

/-- Return both original candidate vectors for a failing local test. -/
def badPairOfSome (i : I) {t : Fin (D.m i) → R} (h : D.localViolation s B i = some t) :
    D.BadPair B :=
  let hp := kernelViolation_pair s (D.system i).origin (D.system i).generators
    (B i) (D.system i).constraints (D.system i).target h
  ⟨i, ⟨(⟨(D.system i).origin, hp.1⟩, D.candidate i t), hp.2.2⟩⟩

/-- Simultaneous visibility or a computed counterexample at a specified patch. -/
def checkLocal [Fintype I] [LinearOrder I] :
    (∀ i, Visible (D.r B i) (D.e i)) ⊕' D.BadPair B :=
  match inspectAll (Finset.univ.sort (· ≤ ·)) (fun _ => by simp)
      (fun i => (D.localViolation s B i).isNone) with
  | .inl h => .inl fun i => (D.localViolation_none_iff s B i).mp
      (Option.isNone_iff_eq_none.mp (h i))
  | .inr i =>
      have hi : (D.localViolation s B i.val).isSome := by
        cases he : D.localViolation s B i.val with
        | some => rfl
        | none => exact (i.property (Option.isNone_iff_eq_none.mpr he)).elim
      .inr (D.badPairOfSome s B i.val (Option.some_get hi).symm)

end SHIGURE.LocalVisibility.Affine.Data
