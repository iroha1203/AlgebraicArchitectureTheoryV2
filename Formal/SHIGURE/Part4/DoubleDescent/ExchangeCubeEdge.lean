import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeData

/-! # One edge of the three-direction comparison of Theorem 10.6

## Implementation notes

Compare a transported transition at both endpoints using the two
vertex equations. After cancellation, the only equation involving
the transition itself is naturality of the exchange on the back face.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type a} [Category.{b} E] {H : Type c} [Category.{d} H]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {E' : Type a'} [Category.{b'} E'] {H' : Type c'} [Category.{d'} H']
  {F : C ⥤ C'} {G : D ⥤ D'} {J : E ⥤ E'} {R : H ⥤ H'}
  {p q : C ⥤ D} {p' q' : E ⥤ H} {m n : C' ⥤ D'} {m' n' : E' ⥤ H'}
  {r : C ⥤ E} {t : D ⥤ H} {s : C' ⥤ E'} {z : D' ⥤ H'}

/-- The exchange along the edge is a map of horizontal transitions. -/
theorem Cube.edge (A : Change p q m n F G) (B : Change p' q' m' n' J R)
    (L : Change p q p' q' r t) (M : Change m n m' n' s z)
    (α : F ⋙ s ≅ r ⋙ J) (β : G ⋙ z ≅ t ⋙ R) (X : Data p q)
    (hs : m'.map (α.hom.app X.obj) ≫ B.src.hom.app (r.obj X.obj) ≫
      R.map (L.src.hom.app X.obj) = M.src.hom.app (F.obj X.obj) ≫
      z.map (A.src.hom.app X.obj) ≫ β.hom.app (p.obj X.obj))
    (ht : n'.map (α.hom.app X.obj) ≫ B.tgt.hom.app (r.obj X.obj) ≫
      R.map (L.tgt.hom.app X.obj) = M.tgt.hom.app (F.obj X.obj) ≫
      z.map (A.tgt.hom.app X.obj) ≫ β.hom.app (q.obj X.obj)) :
    m'.map (α.hom.app X.obj) ≫ (B.move (L.move X)).iso.hom =
      (M.move (A.move X)).iso.hom ≫ n'.map (α.hom.app X.obj) := by
  have w := β.hom.naturality X.iso.hom
  dsimp only [Functor.comp_map] at w
  apply (cancel_mono (B.tgt.hom.app (r.obj X.obj) ≫ R.map (L.tgt.hom.app X.obj))).mp
  simp only [Change.move_iso_hom, Change.move_obj, Functor.map_comp, Category.assoc]
  rw [ht]
  simp only [Iso.inv_hom_id_app_assoc]
  erw [Iso.map_inv_hom_id (L.tgt.app X.obj) R, Category.comp_id,
    ← Category.assoc (z.map (A.tgt.inv.app X.obj)),
    Iso.map_inv_hom_id (A.tgt.app X.obj) z, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc,
    show (m'.map (α.hom.app X.obj) ≫ B.src.hom.app (r.obj X.obj)) ≫
      R.map (L.src.hom.app X.obj) = _ from (Category.assoc _ _ _).trans hs]
  simp only [Category.assoc, w]

end SHIGURE.Transition
