import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Core

/-!
# Coefficient change of primitive diagrams

A raw diagram consists of two primitive structures and an arrow between their
displayed carriers. Under a change of coefficients both structures and the
carrier arrow move to the new fiber. The comparison between the two carrier
displays identifies the endpoints of the transported arrow. This construction
also acts on invertible squares before testing the Laws of either endpoint.
-/

universe w₁ w₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientDiagrams

open CategoryTheory

variable {W₁ : Type w₁} {W₂ : Type w₂} {C₁ : Type c₁} {C₂ : Type c₂}
  [Category.{hw₁} W₁] [Category.{hw₂} W₂] [Category.{hc₁} C₁] [Category.{hc₂} C₂]

/-- Primitive states between displayed carriers, with invertible squares as comparisons. -/
abbrev RawDiagram (p : W₁ ⥤ C₁) := Core (Comma p p)

variable {p₁ : W₁ ⥤ C₁} {p₂ : W₂ ⥤ C₂}
  (structures : W₁ ⥤ W₂) (carriers : C₁ ⥤ C₂) (display : structures ⋙ p₂ ≅ p₁ ⋙ carriers)

/-- Apply one coefficient change to the structures, states and comparisons of raw diagrams. -/
def rawDiagramMap : RawDiagram p₁ ⥤ RawDiagram p₂ :=
  (Comma.map display.hom display.inv).core

/-- The new diagram records the transported endpoints and the change of its original state. -/
theorem rawDiagramMap_obj (x : RawDiagram p₁) :
    (rawDiagramMap structures carriers display).obj x =
      ⟨{ left := structures.obj x.of.left
         right := structures.obj x.of.right
         hom := display.hom.app x.of.left ≫ carriers.map x.of.hom ≫ display.inv.app x.of.right }⟩ :=
  rfl

/-- The source is the coefficient change of the original source structure. -/
theorem rawDiagramMap_left (x : RawDiagram p₁) :
    ((rawDiagramMap structures carriers display).obj x).of.left = structures.obj x.of.left :=
  rfl

/-- The target is the coefficient change of the original target structure. -/
theorem rawDiagramMap_right (x : RawDiagram p₁) :
    ((rawDiagramMap structures carriers display).obj x).of.right = structures.obj x.of.right :=
  rfl

/-- The original state is mapped by the carrier functor between the two display comparisons. -/
theorem rawDiagramMap_state (x : RawDiagram p₁) :
    ((rawDiagramMap structures carriers display).obj x).of.hom =
      display.hom.app x.of.left ≫ carriers.map x.of.hom ≫ display.inv.app x.of.right :=
  rfl

/-- The source component of a transported comparison is the image of its original source map. -/
theorem rawDiagramMap_map_left {x y : RawDiagram p₁} (g : x ⟶ y) :
    ((rawDiagramMap structures carriers display).map g).iso.hom.left = structures.map g.iso.hom.left :=
  rfl

/-- The target component of a transported comparison is the image of its original target map. -/
theorem rawDiagramMap_map_right {x y : RawDiagram p₁} (g : x ⟶ y) :
    ((rawDiagramMap structures carriers display).map g).iso.hom.right = structures.map g.iso.hom.right :=
  rfl

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientDiagrams
