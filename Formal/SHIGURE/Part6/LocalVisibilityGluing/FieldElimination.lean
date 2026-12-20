import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators

/-! # Finite elimination for invisible directions

Theorem 20.19 and the local test of Proposition 20.26.

## Implementation notes

The existing reduction strategy gives generators of the whole kernel,
even in dimension zero. We inspect the other matrix on these columns.
A failed scan returns an actual generator, which supplies a change of
candidate in Proposition 20.26. The decision never enumerates field
elements. The same procedure takes the integer strategy of Lemma 21.24.
-/

namespace SHIGURE.LocalVisibility

open Matrix Smith

universe u
variable {R : Type u} [CommRing R] {m n p : ℕ}

/-- Rectangular finite search for a column on which a linear map is
nonzero. The zero result certifies the whole matrix equality. -/
def findNonzeroColumn [DecidableEq R] (M : Mat R m n) :
    (M = 0) ⊕' {j // M.col j ≠ 0} :=
  match scanBlock (fun i j => M i j = 0) with
  | .inl h => .inl (Matrix.ext h)
  | .inr x => .inr ⟨x.val.2, fun he => x.property (congrFun he x.val.1)⟩

variable [IsDomain R] [DecidableEq R] (D : Strategy R)
variable (B : Mat R m n) (C : Mat R p n)

/-- Theorem 20.19. On the kernel generators from elimination the test
takes the form of a single matrix equality. -/
theorem kernel_test_iff :
    (∀ t, B *ᵥ t = 0 → C *ᵥ t = 0) ↔ C * (D.reduce B).kernelMatrix = 0 := by
  constructor
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro t
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h _ (((D.reduce B).kernelMatrix_iff _).mpr ⟨t, rfl⟩)
  · intro h t ht
    obtain ⟨z, rfl⟩ := ((D.reduce B).kernelMatrix_iff t).mp ht
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

/-- Effective kernel inclusion with an explicit failing parameter. The
column scan and the reduction both terminate on finite matrices. -/
def checkKernel :
    (∀ t, B *ᵥ t = 0 → C *ᵥ t = 0) ⊕' {t // B *ᵥ t = 0 ∧ C *ᵥ t ≠ 0} :=
  match findNonzeroColumn (C * (D.reduce B).kernelMatrix) with
  | .inl h => .inl ((kernel_test_iff D B C).mpr h)
  | .inr j =>
    .inr ⟨(D.reduce B).kernelMatrix.col j.val,
      ((D.reduce B).kernelMatrix_iff _).mpr ⟨Pi.single j.val 1, Matrix.mulVec_single_one _ _⟩,
      by
        rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
        exact j.property⟩

/-- A failed inclusion returns an invisible direction changing the output.
Success is encoded by an absent counterexample. -/
def kernelViolation : Option (Fin n → R) :=
  match checkKernel D B C with
  | .inl _ => none
  | .inr t => some t.val

/-- The scan succeeds precisely for inclusion in (20.6). -/
theorem kernelViolation_none_iff :
    kernelViolation D B C = none ↔ ∀ t, B *ᵥ t = 0 → C *ᵥ t = 0 := by
  unfold kernelViolation
  split
  · exact iff_of_true rfl ‹∀ t, B *ᵥ t = 0 → C *ᵥ t = 0›
  · rename_i t _
    exact iff_of_false (by simp) (fun h => t.property.2 (h _ t.property.1))

/-- Soundness of the concrete direction returned by a failed scan. -/
theorem kernelViolation_some {t} (h : kernelViolation D B C = some t) :
    B *ᵥ t = 0 ∧ C *ᵥ t ≠ 0 := by
  unfold kernelViolation at h
  split at h
  · contradiction
  · rename_i x _
    exact Option.some.inj h ▸ x.property

end SHIGURE.LocalVisibility
