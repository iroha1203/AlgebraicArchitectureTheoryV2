import Formal.SHIGURE.Part4.Ariadne.CycleClassRepresent

/-! # The actual isomorphism classes of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate)

/-- The displacement descends to the quotient of actual repairs. -/
def classify : Components (diagram T) design S → Classes T :=
  Quotient.lift (invariant T S) fun a b i =>
    (same_class T S a b).mp (Groupoid.isIsomorphic_iff_nonempty_hom.mp i)

/-- No two isomorphism classes are collapsed by the quotient coordinate. -/
theorem classify_injective : Function.Injective (classify T S) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro a b h
  exact Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.mpr ((same_class T S a b).mpr h))

/-- Every nonempty permission set yields exactly the same cokernel. -/
def classEquiv (h : S.Nonempty) : Components (diagram T) design S ≃ Classes T :=
  Equiv.ofBijective (classify T S) ⟨classify_injective T S, by
    intro q
    obtain ⟨w,hw⟩ := (LinearMap.range (changeMap T)).mkQ_surjective q
    obtain ⟨a,ha⟩ := result_onto T S h w
    exact ⟨Repair.component a, (congrArg (project T) ha).trans hw⟩⟩

/-- This is the class of the actual affine return operation. -/
theorem class_apply (h : S.Nonempty) (a : Repairs T S) :
    classEquiv T S h (Repair.component a) = project T (result T S a) := rfl

end SHIGURE.Ariadne.RoundTrip
