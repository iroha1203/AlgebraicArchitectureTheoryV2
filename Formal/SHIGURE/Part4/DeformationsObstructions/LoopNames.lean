import Formal.SHIGURE.Part4.DeformationsObstructions.LoopRegions
import Formal.SHIGURE.Part4.DoubleDescent.InclusionRecovery

/-! # Named restrictions in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))

/-- Original domain of a named local or global model. -/
def source : c.Index ⊕ Core (Models U) → DeclarationContext P
  | .inl i => c.piece i
  | .inr _ => U

/-- The unrestricted model belonging to a name. -/
def chosen : (i : c.Index ⊕ Core (Models U)) → Models (source c i)
  | .inl i => p i
  | .inr x => x.of

variable {A B : Region (patches c)}

/-- An available name carries a declaration inclusion. -/
theorem available (i : Tag (Core (Models U)) A) : context c A ≤ source c i.val := by
  rcases i with ⟨i|x,h⟩
  · exact h
  · exact inside c A

/-- The object at a name is the actual restricted model in the core. -/
def model (i : Tag (Core (Models U)) A) : Core (Models (context c A)) :=
  ⟨(res (available c i)).obj (chosen c p i.val)⟩

/-- Underlying object of a named restriction. -/
theorem model_of (i : Tag (Core (Models U)) A) :
    (model c p i).of = (res (available c i)).obj (chosen c p i.val) := rfl

end Native

end SHIGURE.Banded.Loop
