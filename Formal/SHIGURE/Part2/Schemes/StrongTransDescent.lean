import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Strong transformations on descent data

Implementation notes: transition maps are conjugated by the naturality isomorphisms.
Keeping both pseudofunctors abstract lets their coherence laws control every comparison.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

section StrongTransformationDescent

variable {C : Type*} [Category C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
  (T : StrongTrans F G)

/-- Component form of composition coherence, used by the descent comparison. -/
private theorem strongTrans_comp_app {A B D : LocallyDiscrete Cᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D) (h : f ≫ g = fg) (M : F.obj A) :
    (T.naturality fg).hom.toNatTrans.app M ≫
        (G.mapComp' f g fg h).hom.toNatTrans.app ((T.app A).toFunctor.obj M) =
      (T.app D).toFunctor.map ((F.mapComp' f g fg h).hom.toNatTrans.app M) ≫
        (T.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj M) ≫
          (G.map g).toFunctor.map ((T.naturality f).hom.toNatTrans.app M) := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  have eq := congrArg (fun e => e.toNatTrans.app M) (T.naturality_comp f g)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.id_comp, Category.comp_id] using eq

/-- Inverse naturality commutes with the composition comparison on the left. -/
private theorem strongTrans_comp_inv_left {A B D : LocallyDiscrete Cᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D) (h : f ≫ g = fg) (M : F.obj A) :
    (T.naturality fg).inv.toNatTrans.app M ≫
        (T.app D).toFunctor.map ((F.mapComp' f g fg h).hom.toNatTrans.app M) =
      (G.mapComp' f g fg h).hom.toNatTrans.app ((T.app A).toFunctor.obj M) ≫
        (G.map g).toFunctor.map ((T.naturality f).inv.toNatTrans.app M) ≫
          (T.naturality g).inv.toNatTrans.app ((F.map f).toFunctor.obj M) := by
  apply (cancel_epi ((T.naturality fg).hom.toNatTrans.app M)).1
  simp only [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
  rw [strongTrans_comp_app T f g fg h M]
  simp only [Category.assoc, ← Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app]
  simp

/-- The inverse composition comparison commutes with strong naturality. -/
private theorem strongTrans_comp_inv_right {A B D : LocallyDiscrete Cᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ D) (fg : A ⟶ D) (h : f ≫ g = fg) (M : F.obj A) :
    (T.app D).toFunctor.map ((F.mapComp' f g fg h).inv.toNatTrans.app M) ≫
        (T.naturality fg).hom.toNatTrans.app M =
      (T.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj M) ≫
        (G.map g).toFunctor.map ((T.naturality f).hom.toNatTrans.app M) ≫
          (G.mapComp' f g fg h).inv.toNatTrans.app ((T.app A).toFunctor.obj M) := by
  apply (cancel_epi ((T.app D).toFunctor.map ((F.mapComp' f g fg h).hom.toNatTrans.app M))).1
  simp only [← Category.assoc, ← Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app]
  simp only [Category.assoc]
  rw [← reassoc_of% (strongTrans_comp_app T f g fg h M)]
  simp only [Cat.Hom.hom_inv_id_toNatTrans_app]
  simp

/-- Conjugate a transition morphism by the strong naturality isomorphisms. -/
private def strongTransPullHom {X₁ X₂ Y : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    (G.map p.op.toLoc).toFunctor.obj ((T.app (.mk (op X₁))).toFunctor.obj M) ⟶
      (G.map q.op.toLoc).toFunctor.obj ((T.app (.mk (op X₂))).toFunctor.obj N) :=
  (T.naturality p.op.toLoc).inv.toNatTrans.app M ≫
    (T.app (.mk (op Y))).toFunctor.map m ≫ (T.naturality q.op.toLoc).hom.toNatTrans.app N

/-- Conjugating transition morphisms commutes with further pullback. -/
private theorem strongTransPullHom_pull {X₁ X₂ Y Y' : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    (g : Y' ⟶ Y) (gp : Y' ⟶ X₁) (gq : Y' ⟶ X₂)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) :
    strongTransPullHom T (pullHom m g gp gq hp hq) =
      pullHom (strongTransPullHom T m) g gp gq hp hq := by
  simp only [strongTransPullHom, pullHom, Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((T.naturality gp.op.toLoc).inv.toNatTrans.app M),
    strongTrans_comp_inv_left T p.op.toLoc g.op.toLoc gp.op.toLoc _ M]
  rw [strongTrans_comp_inv_right T q.op.toLoc g.op.toLoc gq.op.toLoc _ N]
  have nat := (T.naturality g.op.toLoc).hom.toNatTrans.naturality m
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at nat
  simp only [Category.assoc]
  rw [reassoc_of% nat]
  simp

/-- Apply a strong transformation to every object and transition in descent data.
All descent laws are proved using the naturality and composition coherence of `T`. -/
def strongTransDescentFunctor {X : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ X) :
    F.DescentData f ⥤ G.DescentData f where
  obj D :=
    { obj i := (T.app (.mk (op (U i)))).toFunctor.obj (D.obj i)
      hom _ q _ _ p r hp hr := strongTransPullHom T (D.hom q p r hp hr)
      pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
        rw [← strongTransPullHom_pull T]
        exact congrArg (strongTransPullHom T) (D.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr)
      hom_self _ q _ p hp := by
        dsimp only [strongTransPullHom]
        rw [D.hom_self q p hp]
        simp
      hom_comp _ q _ _ _ p r t hp hr ht := by
        simp only [strongTransPullHom, Category.assoc]
        rw [← Category.assoc ((T.naturality r.op.toLoc).hom.toNatTrans.app _),
          Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp,
          ← Functor.map_comp_assoc, D.hom_comp] }
  map {D E} m :=
    { hom i := (T.app (.mk (op (U i)))).toFunctor.map (m.hom i)
      comm Y q i j p r hp hr := by
        simp only [strongTransPullHom, Category.assoc]
        have natp := (T.naturality p.op.toLoc).inv.toNatTrans.naturality (m.hom i)
        have natr := (T.naturality r.op.toLoc).hom.toNatTrans.naturality (m.hom j)
        dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at natp natr
        rw [← Category.assoc, natp]
        simp only [Category.assoc]
        rw [← Functor.map_comp_assoc, m.comm q p r hp hr, Functor.map_comp]
        rw [Category.assoc, natr] }
  map_id D := DescentData.hom_ext fun i => (T.app _).toFunctor.map_id _
  map_comp m n := DescentData.hom_ext fun i => (T.app _).toFunctor.map_comp _ _

/-- Strong transformations intertwine the canonical descent comparisons.
The components are the given strong naturality isomorphisms; compatibility with
transition maps follows from the composition coherence of the transformation. -/
def strongTransToDescentDataIso {X : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ X) :
    F.toDescentData f ⋙ strongTransDescentFunctor T f ≅
      (T.app (.mk (op X))).toFunctor ⋙ G.toDescentData f :=
  NatIso.ofComponents
    (fun M => DescentData.isoMk
      (fun i => (Cat.Hom.toNatIso (T.naturality (f i).op.toLoc)).app M)
      (by
        intro Y q i j p r hp hr
        dsimp only [Functor.comp_obj, toDescentData, strongTransDescentFunctor,
          DescentData.ofObj, strongTransPullHom, Cat.Hom.toNatIso_hom, Iso.app_hom]
        simp only [Functor.map_comp, Category.assoc]
        apply (cancel_epi ((T.naturality p.op.toLoc).hom.toNatTrans.app
          ((F.map (f i).op.toLoc).toFunctor.obj M))).1
        simp only [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
        simp only [Category.assoc]
        rw [← reassoc_of% (strongTrans_comp_inv_right T (f i).op.toLoc p.op.toLoc
          q.op.toLoc (by grind) M)]
        rw [strongTrans_comp_app T (f j).op.toLoc r.op.toLoc
          q.op.toLoc (by grind) M]))
    (fun m => DescentData.hom_ext fun i =>
      (T.naturality (f i).op.toLoc).hom.toNatTrans.naturality m)

/-- Object projection for `strongTransDescentFunctor`; the normal form is the fiber component. -/
@[simp]
theorem strongTransDescentFunctor_obj_obj {X : C} {I : Type*} {U : I → C}
    (f : ∀ i, U i ⟶ X) (D : F.DescentData f) (i : I) :
    ((strongTransDescentFunctor T f).obj D).obj i =
      (T.app (.mk (op (U i)))).toFunctor.obj (D.obj i) := rfl

/-- Morphism projection for `strongTransDescentFunctor`; the normal form is the fiber map. -/
@[simp]
theorem strongTransDescentFunctor_map_hom {X : C} {I : Type*} {U : I → C}
    (f : ∀ i, U i ⟶ X) {D E : F.DescentData f} (m : D ⟶ E) (i : I) :
    ((strongTransDescentFunctor T f).map m).hom i =
      (T.app (.mk (op (U i)))).toFunctor.map (m.hom i) := rfl

/-- The comparison's hom component reduces to the given strong naturality hom. -/
@[simp]
theorem strongTransToDescentDataIso_hom_app_hom {X : C} {I : Type*} {U : I → C}
    (f : ∀ i, U i ⟶ X) (M : F.obj (.mk (op X))) (i : I) :
    ((strongTransToDescentDataIso T f).hom.app M).hom i =
      (T.naturality (f i).op.toLoc).hom.toNatTrans.app M := rfl

/-- The comparison's inverse component reduces to the given strong naturality inverse. -/
@[simp]
theorem strongTransToDescentDataIso_inv_app_hom {X : C} {I : Type*} {U : I → C}
    (f : ∀ i, U i ⟶ X) (M : F.obj (.mk (op X))) (i : I) :
    ((strongTransToDescentDataIso T f).inv.app M).hom i =
      (T.naturality (f i).op.toLoc).inv.toNatTrans.app M := rfl

/-- Strong naturality transports an actual arrow between two pullbacks. -/
def strongTransHomOnPullbacks {X₁ X₂ Y : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    (G.map p.op.toLoc).toFunctor.obj ((T.app (.mk (op X₁))).toFunctor.obj M) ⟶
      (G.map q.op.toLoc).toFunctor.obj ((T.app (.mk (op X₂))).toFunctor.obj N) :=
  strongTransPullHom T m

/-- The transport keeps the original naturality comparisons on both sides. -/
theorem strongTransHomOnPullbacks_eq {X₁ X₂ Y : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    strongTransHomOnPullbacks T m =
      (T.naturality p.op.toLoc).inv.toNatTrans.app M ≫
        (T.app (.mk (op Y))).toFunctor.map m ≫
          (T.naturality q.op.toLoc).hom.toNatTrans.app N := rfl

/-- Transporting an arrow commutes with every further test pullback. -/
theorem strongTransHomOnPullbacks_pull {X₁ X₂ Y Y' : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    (g : Y' ⟶ Y) (gp : Y' ⟶ X₁) (gq : Y' ⟶ X₂)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) :
    strongTransHomOnPullbacks T (pullHom m g gp gq hp hq) =
      pullHom (strongTransHomOnPullbacks T m) g gp gq hp hq :=
  strongTransPullHom_pull T m g gp gq hp hq

end StrongTransformationDescent

end SHIGURE.SchemeDescent
