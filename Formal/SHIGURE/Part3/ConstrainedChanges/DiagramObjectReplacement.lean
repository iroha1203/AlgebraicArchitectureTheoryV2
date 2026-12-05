import Formal.SHIGURE.Part3.ConstrainedChanges.StrictDiagramCompletion

/-! # Replacing the objects of an actual diagram completion

## Implementation notes

The existing mathlib `Functor.copyObj` transports all arrows by conjugation.
An object in the image of the fixed shape is replaced by its fixed value;
objects outside that image retain their original value. Object injectivity
will make the selected preimage agree with each original fixed object.
No fullness hypothesis is used or built into the definitions.
-/

universe u v u₁ v₁ u₂ v₂
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Functor
variable {J : Type u} [Category.{v} J] {K : Type u₁} [Category.{v₁} K]
  {A : Type u₂} [Category.{v₂} A]

/-- Replace exactly the objects in the image of the fixed shape. -/
def completionReplacedObject (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) (j : J) : A := by
  classical
  exact if h : ∃ k, ι.obj k = j then fixed.obj h.choose else D.fst.of.obj j

/-- The original fixed identification supplies every component of the replacement isomorphism. -/
def completionObjectIso (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) (j : J) :
    D.fst.of.obj j ≅ completionReplacedObject ι fixed D j := by
  classical
  unfold completionReplacedObject
  split_ifs with h
  · exact eqToIso (congrArg D.fst.of.obj h.choose_spec.symm) ≪≫
      (fixedIdentification ι fixed D).app h.choose
  · exact Iso.refl _

/-- Transport all ordinary, possibly noninvertible arrows using mathlib's object replacement. -/
def completionReplacedDiagram (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) : J ⥤ A :=
  D.fst.of.copyObj (completionReplacedObject ι fixed D) (completionObjectIso ι fixed D)

/-- The whole original diagram is isomorphic to its replacement, including every ordinary arrow. -/
def completionReplacementIso (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) : D.fst.of ≅ completionReplacedDiagram ι fixed D :=
  D.fst.of.isoCopyObj (completionReplacedObject ι fixed D) (completionObjectIso ι fixed D)

/-- Retain the original fixed identification after replacing objects. -/
def completionReplacedIdentification (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) : ι ⋙ completionReplacedDiagram ι fixed D ≅ fixed :=
  (isoWhiskerLeft ι (completionReplacementIso ι fixed D)).symm ≪≫
    fixedIdentification ι fixed D

end SHIGURE.ConstrainedChanges
