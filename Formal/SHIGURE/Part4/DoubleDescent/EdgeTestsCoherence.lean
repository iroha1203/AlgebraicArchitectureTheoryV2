import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsData
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeEdge

/-! # Compatibility with diagonal and triple projections in Theorem 10.6

## Implementation notes

For each edge compare restriction along the new direction followed
by the edge with the reverse order. Both comparison maps at the
vertices are fixed before considering the transition. Reuse the edge
of a cube with the chart projection equal to the identity.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b} U] {T : Type c} [Category.{d} T]
  {p q : C ⥤ D}
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {T' : Type c'} [Category.{d'} T'] {p' q' : C' ⥤ D'}
  {F : C ⥤ C'} {G : D ⥤ D'} {R : T ⥤ T'}
  {x y : C ⥤ T} {x' y' : C' ⥤ T'}
  (A : Change p q p' q' F G) (L : Edge p q x y) (M : Edge p' q' x' y')
  (i : F ⋙ x' ≅ x ⋙ R) (j : F ⋙ y' ≅ y ⋙ R)

/-- The two orders of restriction on this edge, compatible with the
chosen comparison at both endpoints. -/
structure Edge.Exchange where
  /-- The comparison between the two orders on the overlap. -/
  iso : G ⋙ M.restrict ≅ L.restrict ⋙ R
  /-- Compatibility with the source projection. -/
  src : ∀ X, i.hom.app X ≫ R.map (L.comparison.src.hom.app X) =
    M.comparison.src.hom.app (F.obj X) ≫ M.restrict.map (A.src.hom.app X) ≫ iso.hom.app (p.obj X)
  /-- Compatibility with the target projection. -/
  tgt : ∀ X, j.hom.app X ≫ R.map (L.comparison.tgt.hom.app X) =
    M.comparison.tgt.hom.app (F.obj X) ≫ M.restrict.map (A.tgt.hom.app X) ≫ iso.hom.app (q.obj X)

variable {A L M i j}

/-- The endpoint comparisons determine the square for the pulled transition. -/
theorem Edge.Exchange.square (W : Edge.Exchange A L M i j) (X : Data p q) :
    i.hom.app X.obj ≫ R.map (L.pull X).hom = (M.pull (A.move X)).hom ≫ j.hom.app X.obj := by
  let B : Change x y x' y' F R := ⟨i, j⟩
  have h := Cube.edge A B L.comparison M.comparison (Iso.refl _) W.iso X
    (by simp only [Iso.refl_hom, NatTrans.id_app]
        erw [x'.map_id, Category.id_comp]
        exact W.src X.obj)
    (by simp only [Iso.refl_hom, NatTrans.id_app]
        erw [y'.map_id, Category.id_comp]
        exact W.tgt X.obj)
  simp only [Iso.refl_hom, NatTrans.id_app] at h
  erw [x'.map_id, Category.id_comp, y'.map_id, Category.comp_id] at h
  change i.hom.app X.obj ≫ R.map (L.pull X).hom ≫ j.inv.app X.obj =
    (M.pull (A.move X)).hom at h
  erw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end SHIGURE.Transition
