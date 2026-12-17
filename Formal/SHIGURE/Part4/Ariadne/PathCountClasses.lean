import Formal.SHIGURE.Part4.Ariadne.PathCountAction

/-! # Isomorphism classes of the two-edge path in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- With a missing permission no distinct repairs become isomorphic. -/
theorem rigid (S : Set design.Candidate) (h : left ∉ S ∨ right ∉ S)
    (a b : Repairs S) (f : a ⟶ b) : a = b := by
  have e := (moves S a b f).property
  rw [frozen S a b h f, add_zero, sub_zero] at e
  exact (pairs S).injective (Subtype.ext (Prod.ext e.1.symm e.2.symm))

/-- The component projection is invertible when either operation is frozen. -/
def rigidClasses (S : Set design.Candidate) (h : left ∉ S ∨ right ∉ S) :
    Components diagram design S ≃ Repairs S where
  toFun := Quotient.lift id fun a b i => by
    obtain ⟨f⟩ := Groupoid.isIsomorphic_iff_nonempty_hom.mp i
    exact rigid S h a b f
  invFun := Repair.component
  left_inv z := Quotient.inductionOn z fun _ => rfl
  right_inv _ := rfl

/-- Under full permission, represent each sum by the pair (t,0). -/
def normal (t : F) : Repairs Set.univ :=
  (pairs Set.univ).symm ⟨(t,0),fun h => (h trivial).elim,fun _ => rfl⟩

/-- Every value of the sum occurs. -/
theorem normal_total (t : F) : total Set.univ (normal t) = t := by
  rw [total, normal, Equiv.apply_symm_apply]
  exact add_zero t

/-- The sum induces the required bijection on actual isomorphism classes. -/
def fullClasses : Components diagram design Set.univ ≃ F where
  toFun := Quotient.lift (total Set.univ) fun a b i =>
    (same_total Set.univ a b).mp (Groupoid.isIsomorphic_iff_nonempty_hom.mp i)
  invFun t := Repair.component (normal t)
  left_inv z := Quotient.inductionOn z fun a =>
    Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.mpr
      ((same_total Set.univ (normal (total Set.univ a)) a).mpr (normal_total _)))
  right_inv := normal_total

end SHIGURE.Ariadne.TwoStep
