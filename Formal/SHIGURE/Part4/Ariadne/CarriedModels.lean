import Formal.SHIGURE.Part4.Ariadne.CarriedOps
import Formal.SHIGURE.Part4.Ariadne.CarriedGamma

/-! # The displayed model and its comparisons in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
open CategoryTheory.Limits SemanticChanges ConstrainedChanges
attribute [local instance] output

namespace Carried

/-- The transported operation family still defines an actual model. -/
def model (A : Recorded H L S) : Models H :=
  Active.regular H (displayed A) (displayed_equivariant A) (displayed_laws A)

/-- The change of presentation acts by the chosen translation on every element. -/
def changeMap (A : Recorded H L S) : RegularMap R (original A) (displayed A) where
  app x b := b + shift A x
  equivariant _ _ _ := add_assoc _ _ _
  square e b := by rw [displayed, add_sub_cancel_right]

/-- This is an isomorphism from the original model to its displayed representative. -/
def modelChange (A : Recorded H L S) : (allowed A).target ≅ model A :=
  RegularMap.modelIso (allowed A).equivariant (allowed A).laws
    (displayed_equivariant A) (displayed_laws A) (changeMap A)

/-- The displayed comparison at each vertex is the conjugated map. -/
def modelComparison {A B : Recorded H L S} (f : A ⟶ B) : model A ≅ model B :=
  RegularMap.modelIso (displayed_equivariant A) (displayed_laws A)
    (displayed_equivariant B) (displayed_laws B) (gammaMap f)

/-- The two comparisons form the same commuting square as for the physical diagrams. -/
theorem model_square {A B : Recorded H L S} (f : A ⟶ B) :
    modelChange A ≪≫ modelComparison f = targetIso f.fst.fst ≪≫ modelChange B := by
  apply Iso.ext
  apply Active.hom_ext
  intro x b
  change R.A x at b
  change gamma f x (b + shift A x) = (comparison f).app x b + shift B x
  rw [gamma, add_sub_cancel_right]

/-- Every displayed comparison respects the changes from the original empty source. -/
theorem change_square {A B : Recorded H L S} (f : A ⟶ B) :
    Active.state (model A) ≫ (modelComparison f).hom = Active.state (model B) :=
  Active.state_comp _

end Carried
end ActionRule
end SHIGURE.Ariadne
