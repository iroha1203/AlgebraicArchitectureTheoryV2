import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Mathlib.CategoryTheory.Quotient

/-! # Two faithful fixed shapes for Definition 8.11 in Proposition 11.5a

## Implementation notes

The map from the presentation of a closed part need not be assumed faithful.
For comparison of existing records, the discrete subcategory on its objects
suffices. To keep all its arrows inside the subcategory, take the quotient
by equality of their ambient images. The fixed diagram factors through this
quotient precisely when it respects that equality.
-/

noncomputable section
namespace SHIGURE.Ariadne.FixedShape
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits ConstrainedChanges
universe i j k l m n
variable {I : Type i} [Category.{j} I] {J : Type k} [Category.{l} J]
  {E : Type m} [Category.{n} E] (F : I ⥤ J) (d : I ⥤ E)

/-- The subcategory containing only the identity arrows of the designated objects. -/
def points : Discrete I ⥤ J := Discrete.functor (fun x => F.obj x)

/-- Faithfulness holds even when the original fixed shape has additional relations. -/
theorem points_faithful : (points F).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- No objects of an injectively indexed fixed diagram are conflated. -/
theorem points_injective (h : Function.Injective F.obj) :
    Function.Injective (points F).obj := by
  rintro ⟨x⟩ ⟨y⟩ e
  exact congrArg Discrete.mk (h e)

/-- The shape retaining every arrow in the image of the fixed presentation. -/
def image : CategoryTheory.Quotient F.homRel ⥤ J :=
  CategoryTheory.Quotient.lift F.homRel F (fun _ _ _ _ h => h)

/-- The quotient changes only morphisms. -/
theorem image_injective (h : Function.Injective F.obj) :
    Function.Injective (image F).obj := by
  rintro ⟨x⟩ ⟨y⟩ e
  exact congrArg (CategoryTheory.Quotient.functor F.homRel).obj (h e)

/-- The image embeds faithfully, even when the presented fixed part does not. -/
theorem image_faithful : (image F).Faithful where
  map_injective := by
    rintro ⟨x⟩ ⟨y⟩ ⟨f⟩ ⟨g⟩ e
    exact CategoryTheory.Quotient.sound F.homRel (f₁ := f) (f₂ := g) e

/-- Precisely the compatibility needed for descent of the reference diagram. -/
def Compatible : Prop := ∀ x y (f g : x ⟶ y), F.map f = F.map g → d.map f = d.map g

/-- Descend a compatible reference to the fixed image subcategory. -/
def reference (h : Compatible F d) : CategoryTheory.Quotient F.homRel ⥤ E :=
  CategoryTheory.Quotient.lift F.homRel d h

/-- Every fixed arrow has its prescribed value after descent. -/
theorem reference_spec (h : Compatible F d) :
    CategoryTheory.Quotient.functor F.homRel ⋙ reference F d h = d :=
  CategoryTheory.Quotient.lift_spec _ _ _

end SHIGURE.Ariadne.FixedShape
