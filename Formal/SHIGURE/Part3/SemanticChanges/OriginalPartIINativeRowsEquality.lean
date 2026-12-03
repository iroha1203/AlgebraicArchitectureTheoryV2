import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeAction

open CategoryTheory

universe j jh m h q qh

namespace SHIGURE.SemanticChanges.OriginalPartII.NativeTheoryPullbacks

variable {J : Type j} [Category.{jh} J] {K : Type q} [Category.{qh} K]

/-- Equality of the native pullback functors and reducts determines the
whole referenced theory action. The laws of the functors are propositions. -/
theorem ext_data {D E : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    (fiber : D.fiber = E.fiber)
    (pull : ∀ {a b : J} (f : a ⟶ b), HEq (D.pull f) (E.pull f))
    (reduct : ∀ a : J, HEq (D.reduct a) (E.reduct a)) : D = E := by
  cases D with
  | mk fiberD pullD idD compD reductD triangleD =>
    cases E with
    | mk fiberE pullE idE compE reductE triangleE =>
      change fiberD = fiberE at fiber
      subst fiberE
      have hp : @pullD = @pullE := by
        funext a b f
        exact eq_of_heq (pull f)
      have hr : reductD = reductE := funext fun a => eq_of_heq (reduct a)
      subst pullE
      subst reductE
      rfl

end SHIGURE.SemanticChanges.OriginalPartII.NativeTheoryPullbacks
