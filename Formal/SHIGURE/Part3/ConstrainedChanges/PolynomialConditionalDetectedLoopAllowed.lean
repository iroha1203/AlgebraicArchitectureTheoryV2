import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRestrictedWordSolutionLoop

/-! # The value needed for a detected loop

## Implementation notes

Reading the membership witness of any such comparison gives a
necessary condition on the value at the specified original record.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Groupoid A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) {F : C ⥤ M} {a : M} (S : A ⥤ EndpointFiber F a)

local notation "records" => (S ⋙ CategoricalPullback.π₁ _ _)
local notation "forgetW" => CategoricalPullback.π₂ e.functor records

/-- If the original record fails the test in (8.1), no comparison
above its prescribed loop can survive on the evaluated solutions. -/
theorem DetectsWordLoop.allowed {Z : Type*} (ev : EndpointFiber F a ⥤ Discrete Z) (V : Set Z)
    {B : Type*} [Category B] (T : EvaluatedFiber (forgetW ⋙ S ⋙ ev) V ⥤ B)
    {x : A} (f : x ⟶ x) (h : DetectsWordLoop e S ev V T f) :
    (ev.obj (S.obj x)).as ∈ V := by
  obtain ⟨y, _, p, _⟩ := h
  subst x
  change (((forgetW ⋙ S ⋙ ev).obj y.fst)).as ∈ V
  rw [Discrete.eq_of_hom y.iso.hom]
  exact y.snd.as.property

end SHIGURE.ConstrainedChanges
