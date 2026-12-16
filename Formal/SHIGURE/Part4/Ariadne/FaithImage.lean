import Formal.SHIGURE.Part4.Ariadne.FaithData

/-! # Descent of the fixed identification in Proposition 11.5a

## Implementation notes

The faithful image retains the fixed generators and their composites. Using the
full subcategory on the same objects could introduce extra ambient arrows whose
values the reference diagram does not specify. The quotient functor keeps every
object, so lifting the identification through it preserves the components used
in Equation (8.2).
-/

noncomputable section
namespace SHIGURE.Ariadne.FixedShape
open CategoryTheory ConstrainedChanges
universe i j k l m n
variable {I : Type i} [Category.{j} I] {J : Type k} [Category.{l} J]
  {E : Type m} [Category.{n} E] (F : I ⥤ J) (d : I ⥤ E)

/-- The fixed presentation factors through its image, including all the face
relations used in Proposition 11.5a. -/
theorem image_spec : CategoryTheory.Quotient.functor F.homRel ⋙ image F = F :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- Every fixed arrow of Proposition 11.5a has its original ambient value. -/
theorem image_map {x y : I} (f : x ⟶ y) :
    (image F).map ((CategoryTheory.Quotient.functor F.homRel).map f) = F.map f :=
  rfl

/-- The identification in Definition 8.11 forces the reference diagram to
respect all identifications of parallel arrows in the ambient presentation. -/
theorem compatible_of_completion (A : DiagramCompletion F d) : Compatible F d := by
  intro x y f g h
  let α := fixedIdentification F d A
  apply (cancel_epi (α.hom.app x)).mp
  rw [← α.hom.naturality f, ← α.hom.naturality g]
  simp only [Functor.comp_map, h]

/-- Characterization of descent of the reference diagram alone. Extending
that diagram to the whole ambient category is a separate problem. -/
theorem compatible_iff_exists_reference :
    Compatible F d ↔ ∃ d' : CategoryTheory.Quotient F.homRel ⥤ E,
      CategoryTheory.Quotient.functor F.homRel ⋙ d' = d := by
  refine ⟨fun h => ⟨reference F d h, reference_spec F d h⟩, ?_⟩
  rintro ⟨d', rfl⟩ x y f g h
  simp only [Functor.comp_map, CategoryTheory.Quotient.sound F.homRel (f₁ := f) (f₂ := g) h]

/-- Descend the entire identification from Definition 8.11 to the fixed image.
The argument `h` lets all completions use a common reference diagram. -/
def imageIdentification (h : Compatible F d) (A : DiagramCompletion F d) :
    image F ⋙ A.fst.of ≅ reference F d h :=
  CategoryTheory.Quotient.natIsoLift F.homRel
    (F := image F ⋙ A.fst.of) (G := reference F d h) (fixedIdentification F d A)

/-- Component used to check Equation (8.2) on each fixed object. -/
theorem imageIdentification_hom_app (h : Compatible F d) (A : DiagramCompletion F d) (x : I) :
    (imageIdentification F d h A).hom.app ((CategoryTheory.Quotient.functor F.homRel).obj x) =
      (fixedIdentification F d A).hom.app x :=
  rfl

/-- The inverse component used for transport in Proposition 11.5a is also preserved. -/
theorem imageIdentification_inv_app (h : Compatible F d) (A : DiagramCompletion F d) (x : I) :
    (imageIdentification F d h A).inv.app ((CategoryTheory.Quotient.functor F.homRel).obj x) =
      (fixedIdentification F d A).inv.app x :=
  rfl

end SHIGURE.Ariadne.FixedShape
