import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryModel
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryFactsTest

/-! # Testing finite evidence and a Law on the partial operation of Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
namespace Test

/-- Changing the domain breaks agreement on the one input needed by the test. -/
theorem needed :
    Keeps (all (read (model true))) (all (read (model true))) {probe} ∧
    ¬ Keeps (all (read (model true))) (all (read (model false))) {probe} := by
  refine ⟨fun _ _ _ h => h,fun k => ?_⟩
  have v : read (model false) probe = Part.some true :=
    k probe rfl _ contrast.2.1
  have b := (Part.eq_some_iff.mp v).choose
  exact Bool.false_ne_true (Eq.symm b)

/-- Existence of an enabled argument does not imply totality.
The test uses the full fixed carrier for the existential witness. -/
theorem holds_some :
    (Law.mk [] .truth (.ex definedAt)).Holds (model false) ∧
    ¬ (Law.mk [()] .truth definedAt).Holds (model false) := by
  constructor
  · intro e _
    exact ⟨false,rfl⟩
  · intro h
    exact witness.2.1 ((verified_iff _ _ _).mpr (h (.cons true .empty) trivial))

end Test

end SHIGURE.Queries
