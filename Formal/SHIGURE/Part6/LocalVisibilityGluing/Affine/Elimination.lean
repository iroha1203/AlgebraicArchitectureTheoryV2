import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Algorithm
import Mathlib.Data.Fintype.OfMap

/-! # Elimination from unordered finite labels

Proposition 20.26 for an input table with arbitrary patch and overlap labels.

## Implementation notes

A list containing each label gives an effective linear order by first
occurrence. This does not require a pre-existing order or a repetition-free
list. The output is expressed solely in the original labels, so the ordering
used to number the rows and columns is internal to the computation.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith
universe r i d
variable {I : Type i} [DecidableEq I]

/-- Order the labels of a finite table by their first occurrence. -/
def tableOrder (xs : List I) (cover : ∀ x, x ∈ xs) : LinearOrder I :=
  LinearOrder.lift' (fun i => xs.idxOf i) fun x _ => (List.idxOf_inj (cover x)).mp

/-- Two positions in the resulting order compare exactly as the corresponding
indices in the supplied list, including in the presence of repetitions. -/
theorem tableOrder_le_iff (xs : List I) (cover : ∀ x, x ∈ xs) (x y : I) :
    (tableOrder xs cover).le x y ↔ xs.idxOf x ≤ xs.idxOf y := Iff.rfl

namespace Data

variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {E : Type d} [DecidableEq E] (D : Data R I E) (s : Strategy R)
variable (is : List I) (ds : List E) (hi : ∀ i, i ∈ is) (hd : ∀ d, d ∈ ds)
variable {b : I → ℕ} {q : E → ℕ}
variable (B : ∀ i, Mat R (b i) (D.n i)) (Q : ∀ d, Mat R (q d) (D.w d))

/-- Proposition 20.26 using only the explicitly listed finite labels and
their equality decisions. -/
def checkFromLists :
    ((∀ i, Visible (D.r B i) (D.e i)) ∧ D.shared.Faithful D.F (D.u Q)) ⊕' D.Failure B Q :=
  letI := Fintype.ofList is hi
  letI := Fintype.ofList ds hd
  letI := tableOrder is hi
  letI := tableOrder ds hd
  D.check s B Q

/-- A different enumeration cannot affect which choices pass the test. -/
theorem checkFromLists_success_iff :
    (∃ h, D.checkFromLists s is ds hi hd B Q = .inl h) ↔
      (∀ i, Visible (D.r B i) (D.e i)) ∧ D.shared.Faithful D.F (D.u Q) := by
  letI := Fintype.ofList is hi
  letI := Fintype.ofList ds hd
  letI := tableOrder is hi
  letI := tableOrder ds hd
  exact D.check_success_iff s B Q

end Data
end SHIGURE.LocalVisibility.Affine
