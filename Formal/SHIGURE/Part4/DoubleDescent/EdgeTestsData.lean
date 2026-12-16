import Formal.SHIGURE.Part4.DoubleDescent.TransitionChange
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Unit and cocycle tests after a change of direction in Theorem 10.6

## Implementation notes

U and T are the families on the diagonal and triple intersections.
A projection to one edge first restricts an overlap isomorphism and
then identifies both ends with the chosen vertex restrictions. This
works for nontrivial comparisons and for a diagonal map that is not
an isomorphism. All indices can be tested together by using product
categories.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b} U] {T : Type c} [Category.{d} T]
  {p q : C ⥤ D}

/-- One comparison on an edge with endpoints fixed. -/
structure Edge (p q : C ⥤ D) (x y : C ⥤ T) where
  /-- Restriction from the overlap to the test. -/
  restrict : D ⥤ T
  /-- The two identifications of the restricted endpoints. -/
  comparison : Change p q x y (𝟭 C) restrict

/-- Restrict a transition to this edge and identify its endpoints. -/
def Edge.pull {x y : C ⥤ T} (L : Edge p q x y) (A : Data p q) :
    x.obj A.obj ≅ y.obj A.obj := (L.comparison.move A).iso

/-- The four projections needed to test the equations of Definition 10.2. -/
structure Tests (p q : C ⥤ D) (U : Type a) [Category.{b} U]
    (T : Type c) [Category.{d} T] where
  /-- The common vertex on the diagonal. -/
  vertex : C ⥤ U
  /-- Restriction to the diagonal. -/
  diag : Edge p q vertex vertex
  /-- Initial vertex on triples. -/
  start : C ⥤ T
  /-- Common vertex of consecutive edges. -/
  middle : C ⥤ T
  /-- Last vertex. -/
  last : C ⥤ T
  /-- First edge. -/
  first : Edge p q start middle
  /-- Second edge. -/
  second : Edge p q middle last
  /-- Direct edge. -/
  outer : Edge p q start last

/-- Normalization on the diagonal and the two paths on triples. -/
def Tests.valid (L : Tests p q U T) : ObjectProperty (Data p q) := fun A =>
  (L.diag.pull A).hom = 𝟙 _ ∧
  (L.first.pull A).hom ≫ (L.second.pull A).hom = (L.outer.pull A).hom

end SHIGURE.Transition
