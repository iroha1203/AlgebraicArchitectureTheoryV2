import Formal.SHIGURE.Part4.Ariadne.PathPullData

/-! # No two distinct overlap vectors are isomorphic in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory Limits

/-- Every comparison in the actual pullback preserves the chosen vector. -/
theorem seam_arrow {a b : Ordinary} (f : a ⟶ b) : seam a = seam b := by
  have e := congrArg (seamHom _ _) f.w
  rw [seam_comp, seam_comp, leg_zero, leg_zero, zero_add, add_zero] at e
  exact e.symm

/-- Both components are unique when the square commutes. -/
theorem ordinary_thin (a b : Ordinary) : Subsingleton (a ⟶ b) := by
  letI := sideUnique false a.fst b.fst
  letI := sideUnique true a.snd b.snd
  exact ⟨fun _ _ => CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The overlap translations by zero and one are never identified. -/
theorem distinct_crossings : IsEmpty (crossing 0 ⟶ crossing 1) := by
  constructor
  intro f
  have h := seam_arrow f
  rw [seam_crossing, seam_crossing] at h
  exact zero_ne_one h

/-- Exactly three objects before passing to isomorphism classes. -/
theorem ordinary_card : Nat.card Ordinary = 3 :=
  (Nat.card_congr seamEquiv).trans (Nat.card_zmod 3)

end SHIGURE.Ariadne.TwoStep
