import Formal.SHIGURE.Part4.DoubleDescent.TransitionData
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Transport between two pairs of restrictions in Theorem 10.6

## Implementation notes

The left and right comparison isomorphisms may differ. Requiring the
two functor squares to commute strictly would suppress the standard
pullback comparisons of Definition 10.4. Retain the two isomorphisms
separately and insert both in the new transition.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {p q : C ⥤ D} {p' q' : C' ⥤ D'}

/-- Change of the chart and overlap categories, with the two comparison isomorphisms. -/
structure Change (p q : C ⥤ D) (p' q' : C' ⥤ D') (F : C ⥤ C') (G : D ⥤ D') where
  /-- Comparison at the source of the transition. -/
  src : F ⋙ p' ≅ p ⋙ G
  /-- Comparison at its target. -/
  tgt : F ⋙ q' ≅ q ⋙ G

namespace Change
variable {F : C ⥤ C'} {G : D ⥤ D'} (L : Change p q p' q' F G)

/-- Transport one transition, with the two canonical comparisons inserted. -/
def move (A : Data p q) : Data p' q' where
  obj := F.obj A.obj
  iso := L.src.app A.obj ≪≫ G.mapIso A.iso ≪≫ (L.tgt.app A.obj).symm

/-- The square for a transported arrow before testing commutativity. -/
theorem square {A B : Data p q} (f : A.obj ⟶ B.obj) :
    p'.map (F.map f) ≫ (L.move B).iso.hom = (L.move A).iso.hom ≫ q'.map (F.map f) ↔
      G.map (p.map f ≫ B.iso.hom) = G.map (A.iso.hom ≫ q.map f) := by
  have s := L.src.hom.naturality f
  have t := L.tgt.inv.naturality f
  dsimp only [Functor.comp_map] at s t
  change p'.map (F.map f) ≫ L.src.hom.app B.obj ≫ G.map B.iso.hom ≫ L.tgt.inv.app B.obj =
    (L.src.hom.app A.obj ≫ G.map A.iso.hom ≫ L.tgt.inv.app A.obj) ≫ q'.map (F.map f) ↔ _
  rw [← Category.assoc, s, Category.assoc, Category.assoc, Category.assoc, ← t,
    cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono, G.map_comp, G.map_comp]

/-- Descent of local maps is functorial without an equivalence assumption. -/
def apply : Data p q ⥤ Data p' q' where
  obj := L.move
  map f := ⟨F.map f.app, (L.square f.app).mpr (congrArg G.map f.comm)⟩
  map_id A := hom_ext (F.map_id A.obj)
  map_comp f g := hom_ext (F.map_comp f.app g.app)

/-- The object action is transport by the two comparisons. -/
theorem apply_obj (A : Data p q) : L.apply.obj A = L.move A := rfl

/-- The changed chart is independent of the comparison isomorphisms. -/
theorem move_obj (A : Data p q) : (L.move A).obj = F.obj A.obj := rfl

/-- The overlap arrow uses the source comparison and the inverse target comparison. -/
theorem move_iso_hom (A : Data p q) :
    (L.move A).iso.hom =
      L.src.hom.app A.obj ≫ G.map A.iso.hom ≫ L.tgt.inv.app A.obj := rfl

/-- The original family of local maps is carried by the chart functor. -/
theorem apply_app {A B : Data p q} (f : A ⟶ B) : (L.apply.map f).app = F.map f.app := rfl

end Change
end SHIGURE.Transition
