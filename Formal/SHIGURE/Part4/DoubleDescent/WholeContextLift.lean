import Formal.SHIGURE.Part4.DoubleDescent.TransitionEquivalence

/-! # Fixing the original charts of the declaration comparison in Theorem 10.6

## Implementation notes

Use full faithfulness only on overlaps. A quasi-inverse for the
entire change of presentation could replace the prescribed chart and
its arrows by isomorphic ones. Instead pull back just the overlap
identification and verify compatibility for each original arrow.
-/

noncomputable section
namespace SHIGURE.Transition.Change
open CategoryTheory
universe u v w t a b c d e l k m
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type a} [Category.{b} C'] {D' : Type c} [Category.{d} D']
  {A : Type e} [Category.{l} A]
  {p q : C ⥤ D} {p' q' : C' ⥤ D'} {F : C ⥤ C'} {G : D ⥤ D'}
  (L : Change p q p' q' F G) [G.Full] [G.Faithful]
  (X : A ⥤ C) (Y : A ⥤ Data p' q') (i : X ⋙ F ≅ Y ⋙ forget p' q')

/-- Transport the specified transition to the original pair of endpoints. -/
def liftAt (Z : A) : Data p q :=
  ⟨X.obj Z, G.preimageIso ((L.src.app (X.obj Z)).symm ≪≫ p'.mapIso (i.app Z) ≪≫
    (Y.obj Z).iso ≪≫ (q'.mapIso (i.app Z)).symm ≪≫ L.tgt.app (X.obj Z))⟩

/-- The chart identification respects precisely the given overlap isomorphism. -/
def liftAtIso (Z : A) : L.apply.obj (L.liftAt X Y i Z) ≅ Y.obj Z := by
  refine isoMk (i.app Z) ?_
  simp [apply_obj, move_iso_hom, move_obj, liftAt]
  have h : q'.map (i.inv.app Z) ≫ q'.map (i.hom.app Z) = 𝟙 (q'.obj (Y.obj Z).obj) :=
    (q'.mapIso (i.app Z)).inv_hom_id
  rw [h, Category.comp_id]

/-- The prescribed chart arrow is compatible with the recovered transitions. -/
theorem liftAt_comm {Z W : A} (f : Z ⟶ W) :
    p.map (X.map f) ≫ (L.liftAt X Y i W).iso.hom =
      (L.liftAt X Y i Z).iso.hom ≫ q.map (X.map f) := by
  let g := (L.liftAtIso X Y i Z).hom ≫ Y.map f ≫ (L.liftAtIso X Y i W).inv
  have eq : F.map (X.map f) = g.app := by
    change F.map (X.map f) = i.hom.app Z ≫ (Y.map f).app ≫ i.inv.app W
    have h : F.map (X.map f) ≫ i.hom.app W = i.hom.app Z ≫ (Y.map f).app :=
      i.hom.naturality f
    rw [← Category.assoc, ← h, Category.assoc, i.hom_inv_id_app]
    exact (Category.comp_id _).symm
  apply G.map_injective
  apply (L.square (A := L.liftAt X Y i Z) (B := L.liftAt X Y i W) (X.map f)).mp
  rw [eq]
  exact g.comm

/-- Lift the overlap isomorphisms, retaining the chosen chart functor. -/
def liftCharts : A ⥤ Data p q where
  obj := L.liftAt X Y i
  map f := ⟨X.map f, L.liftAt_comm X Y i f⟩
  map_id Z := hom_ext (X.map_id Z)
  map_comp f g := hom_ext (X.map_comp f g)

/-- The entire comparison with the field presentation, on all arrows. -/
def liftChartsIso : L.liftCharts X Y i ⋙ L.apply ≅ Y :=
  NatIso.ofComponents (L.liftAtIso X Y i) fun f => hom_ext (i.hom.naturality f)

end SHIGURE.Transition.Change
