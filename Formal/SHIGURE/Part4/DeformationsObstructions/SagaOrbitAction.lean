import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionKernel

/-! # The semantic quotient acts on the original states in Theorem 12.6

## Implementation notes

Descend the word action using hypothesis 1. This gives an action even on
empty fibers and before comparison with the equation coefficients. Transport
along the coefficient isomorphism would presuppose the completeness tests.
-/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

universe a b
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}
namespace Actions
variable {L : Reading P E} (D : Actions.{u,v,w,t,r,s,a,b} L)
attribute [local instance] words

/-- Hypothesis 1 makes the translation in `quotientAction` independent of the word. -/
private theorem vadd_of_related (A : Cᵒᵖ) (x : D.X.obj A) (g k : P.Word A)
    (h : QuotientAddGroup.leftRel (P.rel A) g k) : g +ᵥ x = k +ᵥ x := by
  have ht := D.trivial A (-g + k) (QuotientAddGroup.leftRel_apply.mp h) x
  calc
    g +ᵥ x = g +ᵥ ((-g + k) +ᵥ x) := by rw [ht]
    _ = k +ᵥ x := by rw [← add_vadd, add_neg_cancel_left]

/-- The semantic group acts by representatives using only the word laws of Theorem 12.6. -/
def quotientAction (A : Cᵒᵖ) : AddAction (P.Group A) (D.X.obj A) where
  vadd q x := Quotient.liftOn q (fun g : P.Word A => g +ᵥ x) (D.vadd_of_related A x)
  zero_vadd x := zero_vadd (P.Word A) x
  add_vadd q r x := by
    obtain ⟨g, rfl⟩ := P.project_onto A q
    obtain ⟨k, rfl⟩ := P.project_onto A r
    exact add_vadd g k x

attribute [local instance] quotientAction

/-- Evaluate `quotientAction` on a projected repair word by the original translation. -/
theorem project_vadd (A : Cᵒᵖ) (g : P.Word A) (x : D.X.obj A) :
    P.project A g +ᵥ x = g +ᵥ x := rfl

/-- The restriction law in hypothesis 1 descends to all semantic coefficients. -/
theorem quotient_map {A B : Cᵒᵖ} (f : A ⟶ B) (q : P.Group A) (x : D.X.obj A) :
    D.X.map f (q +ᵥ x) = P.cut f q +ᵥ D.X.map f x := by
  obtain ⟨g, rfl⟩ := P.project_onto A q
  rw [P.cut_project, D.project_vadd, D.project_vadd]
  exact D.word_map f g x

end Actions

end SHIGURE.Saga
