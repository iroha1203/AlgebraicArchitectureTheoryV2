import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators

/-! # Deciding kernel inclusion for affine observations (Theorem 18.12)

## Implementation notes

On differences of affine parameters, `A` records the selected slots and `B` records
the output. Enumerating all parameter differences would require a finite domain.
Instead, the Smith generators from Lemma 21.24 reduce the test to one finite
matrix equality, including when the kernel basis is empty.
-/

namespace SHIGURE.Smith

open Matrix
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [DecidableEq R] {l n r : ℕ}

/-- The kernel criterion in Theorem 18.12. For the effective domains of Theorem 18.3,
`Form.kernelMatrix_iff` gives every difference invisible to the selected slots. -/
theorem kernel_inclusion_iff (D : Strategy R) (A : Mat R l n) (B : Mat R r n) :
    (∀ t, A *ᵥ t = 0 → B *ᵥ t = 0) ↔ B * (D.reduce A).kernelMatrix = 0 := by
  constructor
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro s
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h _ (((D.reduce A).kernelMatrix_iff _).mpr ⟨s, rfl⟩)
  · intro h t ht
    obtain ⟨s, rfl⟩ := ((D.reduce A).kernelMatrix_iff t).mp ht
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

/-- Decide the direction test of Theorem 18.12 using the reduction strategy and
decidable coefficient equality available over the integers and effective fields. -/
def decideKernelInclusion (D : Strategy R) (A : Mat R l n) (B : Mat R r n) :
    Decidable (∀ t, A *ᵥ t = 0 → B *ᵥ t = 0) :=
  decidable_of_iff _ (Matrix.ext_iff.trans (kernel_inclusion_iff D A B).symm)

end SHIGURE.Smith
