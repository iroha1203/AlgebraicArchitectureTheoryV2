import Formal.SHIGURE.Part4.Ariadne.RuleRecordInvariant
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # The actual conditional change groupoid of Proposition 11.5a

## Implementation notes

Keep the semantic change in the arrow category of all active models.
Take its source in the core of the model category, so the first fiber
still contains an actual source identification. Evaluation is constant
in the discrete singleton and the permitted subset is the entire singleton.
The fixed and forbidden tests are imposed exclusively by the rule.
-/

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

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (W : Type s)

/-- The active universe of the regular targets is the universe of the projection kernel. -/
abbrev Models (H : Frame K R) := Active.{u,v,w,t,i,j,m,n,_,_,t} H

/-- The chosen fixed source is the actual empty action model. -/
def basePoint (H : Frame K R) : ModelGroupoid (Models H) := ⟨Active.initialModel H⟩

/-- Send an admissible record to its change and each comparison to its commuting square. -/
def changes : Adm H L S W ⥤ ChangeGroupoid (Models H) where
  obj A := change _ (accepted A).change
  map f := ⟨Arrow.isoMk (Iso.refl _) (targetIso f) (state_square f (Iso.refl _)).symm⟩
  map_id _ := Core.hom_ext (Arrow.hom_ext _ _ rfl (Active.hom_ext fun _ _ => rfl))
  map_comp _ _ := Core.hom_ext (Arrow.hom_ext _ _ rfl (Active.hom_ext fun _ _ => rfl))

/-- The endpoint of Construction 8.8 is the source of that very arrow. -/
def endpoint : Adm H L S W ⥤ ModelGroupoid (Models H) :=
  changes H L S W ⋙ source _

/-- No evaluation constraint beyond the primitive acceptance conditions. -/
def evaluation : EndpointFiber (endpoint H L S W) (basePoint H) ⥤ Discrete Unit :=
  (Functor.const _).obj ⟨()⟩

/-- The conditional change family of Proposition 11.5a for the chosen label type. -/
abbrev Family :=
  ConditionalFiber (endpoint H L S W) (basePoint H) (evaluation H L S W) Set.univ

/-- An admissible output with the canonical identification and evaluation witness. -/
def includeRecord (A : Adm H L S W) : Family H L S W :=
  conditionalFiberObj _ _ _ _ A (Iso.refl _) ⟨(), trivial⟩ rfl

end ActionRule
end SHIGURE.Ariadne
