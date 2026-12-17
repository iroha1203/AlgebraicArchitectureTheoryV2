import Formal.SHIGURE.Part4.Ariadne.CyclePullDifference

/-! # All connected components of the empty-scope pullback in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory Limits
variable (T : A ≃ₗ[F] A)

/-- The classes of the actual categorical pullback. -/
abbrev PullClasses := Quotient (isIsomorphicSetoid (Ordinary T))

/-- The second translation minus the first, modulo changes of the return label. -/
def seamClass : PullClasses T → Classes T :=
  Quotient.lift (fun a => project T (displacement T a)) (fun a b => (seam_iso T a b).mp)

/-- A seam with zero first translation realizes each displacement. -/
theorem realize_seam (w : A) : displacement T (crossing T (0,w)) = w := by
  rw [displacement, seam_crossing]
  exact sub_zero _

/-- Every class occurs and the quotient separates all components. -/
def pullClasses : PullClasses T ≃ Classes T :=
  Equiv.ofBijective (seamClass T) ⟨by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact Quotient.sound ((seam_iso T a b).mpr h), by
    intro q
    obtain ⟨w,h⟩ := (LinearMap.range (changeMap T)).mkQ_surjective q
    exact ⟨Quotient.mk _ (crossing T (0,w)), (congrArg (project T) (realize_seam T w)).trans h⟩⟩

end SHIGURE.Ariadne.RoundTrip
