import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRelative
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStageTest

/-! # Checking the inverse limit on the loop presentation in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne Ariadne.CellExample Ariadne.ReferenceExample
namespace Test

/-- The projection to the first stage of the loop example has the
same value after passage to the inverse limit. -/
theorem first_projection {G : Type*} [CommGroup G] (g : G) :
    (relativeIso loopCover firstLoop (frame g)).hom ≫
      evaluate (transition loopCover firstLoop (frame g)) 0 =
      project loopCover firstLoop (frame g) 0 :=
  relativeIso_evaluate _ _ _ _

/-- There is only one compatible endomorphism over the prescribed projections. -/
theorem identity_only {G : Type*} [CommGroup G] (g : G)
    (f : original firstLoop (frame g) ⟶ original firstLoop (frame g))
    (h : ∀ a, f ≫ project loopCover firstLoop (frame g) a =
      project loopCover firstLoop (frame g) a) : f = 𝟙 _ :=
  (relative_universal loopCover firstLoop (frame g) _
    (project_transition loopCover firstLoop (frame g))).unique h (fun _ => Category.id_comp _)

end Test

end SHIGURE.Exhaustion
