import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionData

/-! # Relations and stabilizing words on occupied fibers in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

universe a b
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}
namespace Actions
variable {L : Reading P E} (D : Actions.{u,v,w,t,r,s,a,b} L)
attribute [local instance] words shifts

/-- The actual comparison is equivariant for all words. -/
theorem equivariant (A : Cᵒᵖ) (g : P.Word A) (x : D.X.obj A) :
    D.β A (g +ᵥ x) = L.extend A g +ᵥ D.β A x := by
  apply word_equivariant
  intro d y
  rw [Reading.extend_of]
  exact D.generator A d y

/-- Freeness of the equation action detects any stabilizing word. -/
theorem fixed_zero (A : Cᵒᵖ) (g : P.Word A) (x : D.X.obj A) (h : g +ᵥ x = x) :
    L.extend A g = 0 :=
  stabilizer_zero (L.extend A) (D.β A) (D.equivariant A) (fun y => (D.orbit A y).1) g x h

/-- This direction of kernel equality uses a local state, never completeness. -/
theorem relation (A : Cᵒᵖ) (x : D.X.obj A) : P.rel A ≤ (L.extend A).ker :=
  fun g hg => D.fixed_zero A g x (D.trivial A g hg x)

/-- The first completeness test suffices for the stabilizer calculation. -/
theorem stabilizer (A : Cᵒᵖ) (h : (L.extend A).ker ≤ P.rel A)
    (g : P.Word A) (x : D.X.obj A) : g +ᵥ x = x ↔ g ∈ P.rel A :=
  ⟨fun hg => h (D.fixed_zero A g x hg),fun hg => D.trivial A g hg x⟩

end Actions

end SHIGURE.Saga
