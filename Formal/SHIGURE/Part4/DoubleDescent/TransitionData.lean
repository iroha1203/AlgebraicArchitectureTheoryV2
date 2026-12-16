import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Comma.Arrow

/-! # A transition between two restrictions in Definition 10.4

## Implementation notes

Use a single object of the product of the chart categories for the local
objects. The two restriction functors land in the product over overlaps.
In a comma category there would be two independent chart objects and two
independent families of arrows. A transition here uses one of each,
with an isomorphism only on the overlap. Its square is a mathlib arrow
morphism. Diagonal, cocycle and related conditions can then be imposed
on the objects by a full subcategory.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {p q : C ⥤ D} {p' q' : C' ⥤ D'}

/-- Local data before the unit and triple equations are imposed. -/
structure Data (p q : C ⥤ D) where
  /-- All local objects. -/
  obj : C
  /-- The comparison from the first restriction to the second. -/
  iso : p.obj obj ≅ q.obj obj

/-- A family of local maps satisfying the overlap equation. -/
structure Hom (A B : Data p q) where
  /-- A map in the chart category, with no invertibility requirement. -/
  app : A.obj ⟶ B.obj
  /-- The same family is used at both ends of the transition. -/
  comm : p.map app ≫ B.iso.hom = A.iso.hom ≫ q.map app

/-- The overlap equation is a property of the given map. -/
@[ext] theorem hom_ext {A B : Data p q} {f g : Hom A B} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  congr

/-- Composition on all structure maps, including noninvertible ones. -/
instance category : Category (Data p q) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, by simp⟩
  comp f g := ⟨f.app ≫ g.app, by
    rw [p.map_comp, q.map_comp, Category.assoc, g.comm, ← Category.assoc,
      f.comm, Category.assoc]⟩
  id_comp f := hom_ext (Category.id_comp f.app)
  comp_id f := hom_ext (Category.comp_id f.app)
  assoc f g h := hom_ext (Category.assoc f.app g.app h.app)

/-- The projection to local objects. -/
def forget (p q : C ⥤ D) : Data p q ⥤ C where
  obj A := A.obj
  map f := f.app

/-- Overlap squares have no extra morphism data. -/
instance forgetFaithful : (forget p q).Faithful := ⟨fun {_ _ _ _} h => hom_ext h⟩

/-- Read a transition as a mathlib arrow and its maps as commutative squares. -/
def arrow (p q : C ⥤ D) : Data p q ⥤ Arrow D where
  obj A := Arrow.mk A.iso.hom
  map f := Arrow.homMk (p.map f.app) (q.map f.app) f.comm
  map_id A := by
    apply Arrow.hom_ext
    · exact p.map_id A.obj
    · exact q.map_id A.obj
  map_comp f g := by
    apply Arrow.hom_ext
    · exact p.map_comp f.app g.app
    · exact q.map_comp f.app g.app

/-- A square of isomorphisms gives an identification of the two transition objects. -/
def isoMk {A B : Data p q} (e : A.obj ≅ B.obj)
    (h : p.map e.hom ≫ B.iso.hom = A.iso.hom ≫ q.map e.hom) : A ≅ B where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    apply (cancel_epi (p.mapIso e).hom).mp
    change p.map e.hom ≫ _ = p.map e.hom ≫ _
    rw [Iso.map_hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
      Iso.map_hom_inv_id, Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

end SHIGURE.Transition
