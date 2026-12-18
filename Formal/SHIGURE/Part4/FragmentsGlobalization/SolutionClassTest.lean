import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionClasses
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeMapTest

/-! # A comparison arrow retained by descent and lost by classes -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw Banded.Loop.Native

/-- On the two-piece cover of the primitive theory of Chapter 3,
the bit swap and the identity agree in the quotient. Retaining their
comparison data recovers the original nonidentity arrow by descent. -/
theorem lost_swap :
    ∃ (x : Core (Models withoutLaw)) (f : x ⟶ x), f ≠ 𝟙 x ∧
      (classes _).map f = (classes _).map (𝟙 x) ∧
      ¬ (classes (Core (Models withoutLaw))).Faithful ∧
      let p := fun i => x.of.restrict (primitiveCover.subset i)
      let v := view primitiveCover p
      descend primitiveCover p (x := x) (y := x) _
        (v.matching (x := x) (y := x) f) = f := by
  obtain ⟨x,f,h,e⟩ := Banded.Loop.Native.Test.swap_recovered
  exact ⟨x,f,h,classes_loop _ f,not_faithful _ h,e⟩

end SHIGURE.Solutions
