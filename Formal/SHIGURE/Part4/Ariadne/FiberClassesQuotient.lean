import Formal.SHIGURE.Part4.Ariadne.FiberClassesAction

/-! # The difference map on the actual isomorphism classes -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open ConstrainedChanges
variable (F : C ⟶ D) (k : Object D (F.f 2 δ))
variable (x y z : Fiber F k)

/-- Components of the homotopy fiber with its triangle condition. -/
abbrev Classes := Quotient (isIsomorphicSetoid (Fiber F k))

/-- A fiber object determines a component. -/
def component : Classes F k := Quotient.mk _ x

/-- The difference class only depends on the two components. -/
def classDiff : Classes F k → Classes F k → (Cone.complex F).homology 0 :=
  Quotient.lift₂ (gap F k) (by
    intro a b c d hac hbd
    have e : gap F k c a = 0 :=
      (gap_zero F k a c).mpr (Groupoid.isIsomorphic_iff_nonempty_hom.mp hac)
    have f : gap F k d b = 0 :=
      (gap_zero F k b d).mpr (Groupoid.isIsomorphic_iff_nonempty_hom.mp hbd)
    have g := gap_add F k c a b
    have h := gap_add F k c d b
    rw [e, zero_add] at g
    rw [f, add_zero] at h
    exact g.trans h.symm)

/-- Additivity of the graded difference on isomorphism classes. -/
theorem class_diff_add (a b c : Classes F k) :
    classDiff F k a b + classDiff F k b c = classDiff F k a c := by
  refine Quotient.inductionOn a fun x => ?_
  refine Quotient.inductionOn b fun y => ?_
  exact Quotient.inductionOn c fun z => gap_add F k x y z

/-- Zero difference characterizes equality in the quotient. -/
theorem class_diff_zero (a b : Classes F k) : classDiff F k a b = 0 ↔ a = b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change gap F k x y = 0 ↔ component F k x = component F k y
  rw [gap_zero, ← Groupoid.isIsomorphic_iff_nonempty_hom, eq_comm]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-- The difference from a chosen component is a bijection onto cohomology. -/
theorem class_diff_bijective (b : Classes F k) :
    Function.Bijective (fun a => classDiff F k a b) := by
  constructor
  · intro a c h
    apply (class_diff_zero F k a c).mp
    apply add_right_cancel (b := classDiff F k c b)
    rw [class_diff_add, zero_add]
    exact h
  · refine Quotient.inductionOn b fun y => ?_
    intro q
    obtain ⟨x,h⟩ := gap_onto F k y q
    exact ⟨component F k x,h⟩

end SHIGURE.Ariadne.Recovery
