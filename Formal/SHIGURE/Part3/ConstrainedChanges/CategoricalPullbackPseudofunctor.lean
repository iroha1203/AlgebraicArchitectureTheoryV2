import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Functor.Cat

/-! # Two-fiber products of category-valued pseudofunctors

The family construction in Construction 8.8, Corollary 8.9 and Theorem
8.12 is performed fiberwise, with the supplied strong naturality squares
inserted into each transported gluing isomorphism. Unit, composite and
three-stage coherence are derived from the source pseudofunctors and
strong transformations. The construction is iterated for the evaluation
fiber, so it includes both coefficient and declaration-context transport.
-/

universe b h u₁ u₂ u₃ v₁ v₂ v₃

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{h} B]

/-- A pseudonatural comparison over an ordinary base, with independently sized
source and target categories. The equations are the components of the strong
transformation unit and composition laws in Cat. -/
structure FamilyComparison
    (F : Pseudofunctor (LocallyDiscrete B) Cat.{v₁,u₁})
    (G : Pseudofunctor (LocallyDiscrete B) Cat.{v₂,u₂}) where
  app (a : B) : F.obj ⟨a⟩ ⥤ G.obj ⟨a⟩
  naturality {a b : B} (f : a ⟶ b) :
    (F.map f.toLoc).toFunctor ⋙ app b ≅ app a ⋙ (G.map f.toLoc).toFunctor
  unit (a : B) (x : F.obj ⟨a⟩) :
    (naturality (𝟙 a)).hom.app x ≫ (Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.app ((app a).obj x) =
      (app a).map ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).hom.app x)
  composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj ⟨a⟩) :
    (naturality (f ≫ g)).hom.app x ≫
        (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom.app ((app a).obj x) =
      (app c).map ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).hom.app x) ≫
        (naturality g).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
        (G.map g.toLoc).toFunctor.map ((naturality f).hom.app x)

variable {U V : Pseudofunctor (LocallyDiscrete B) Cat.{v₁,u₁}}

/-- Read the components and coherence of a mathlib strong transformation. -/
def FamilyComparison.ofStrong (e : Pseudofunctor.StrongTrans U V) : FamilyComparison U V where
  app a := (e.app ⟨a⟩).toFunctor
  naturality f := Cat.Hom.toNatIso (e.naturality f.toLoc)
  unit := by
    intro a x
    have law := congrArg (fun z => z.toNatTrans.app x) (e.naturality_id ⟨a⟩)
    dsimp at law ⊢
    simpa only [Category.id_comp, Category.comp_id] using law
  composition := by
    intro a b c f g x
    have law := congrArg (fun z => z.toNatTrans.app x) (e.naturality_comp f.toLoc g.toLoc)
    dsimp at law ⊢
    simpa only [Category.id_comp, Category.comp_id] using law

/-- In a common Cat universe these very data are a mathlib strong transformation. -/
def FamilyComparison.toStrong (e : FamilyComparison U V) : Pseudofunctor.StrongTrans U V where
  app a := Functor.toCatHom (e.app a.as)
  naturality f := Cat.Hom.isoMk (e.naturality f.as)
  naturality_naturality := by
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have : η = 𝟙 f := Subsingleton.elim _ _
    simp [this]
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simpa using e.unit a.as x
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simpa using e.composition f.as g.as x

variable (F : Pseudofunctor (LocallyDiscrete B) Cat.{v₁,u₁})
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{v₂,u₂})
  (H : Pseudofunctor (LocallyDiscrete B) Cat.{v₃,u₃})
  (α : FamilyComparison F H) (β : FamilyComparison G H)

/-- The genuine mathlib two-fiber product at each base object. For
Construction 8.8 the right leg first fixes the endpoint, then the second
application of this construction imposes the evaluation subfunctor. -/
abbrev TwoPullbackFiber (b : B) :=
  CategoricalPullback (α.app b) (β.app b)

/-- Transport inserts both strong naturality comparisons around the
image of the original gluing isomorphism. -/
def twoPullbackTransport {a b : B} (f : a ⟶ b) :
    TwoPullbackFiber F G H α β a ⥤ TwoPullbackFiber F G H α β b :=
  pullbackMap (F.map f.toLoc).toFunctor (H.map f.toLoc).toFunctor
    (G.map f.toLoc).toFunctor
    (α.naturality f)
    (β.naturality f)

/-- The unit comparison acts by the source-family unit comparisons on
both components; the strong-transformation unit laws give its square. -/
def twoPullbackUnit (a : B) :
    twoPullbackTransport F G H α β (𝟙 a) ≅
      𝟭 (TwoPullbackFiber F G H α β a) :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).app x.fst)
      ((Cat.Hom.toNatIso (G.mapId ⟨a⟩)).app x.snd) (by
        dsimp [twoPullbackTransport, pullbackMap]
        have hl := α.unit a x.fst
        have hr := β.unit a x.snd
        dsimp at hl hr
        rw [← hl, ← hr]
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
        simp))
    (by
      intro x y k
      apply CategoricalPullback.hom_ext
      · exact (F.mapId ⟨a⟩).hom.toNatTrans.naturality k.fst
      · exact (G.mapId ⟨a⟩).hom.toNatTrans.naturality k.snd)

/-- The composite comparison keeps both family composition comparisons.
No strict coefficient/theory action is assumed. -/
def twoPullbackComposition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    twoPullbackTransport F G H α β (f ≫ g) ≅
      twoPullbackTransport F G H α β f ⋙ twoPullbackTransport F G H α β g :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).app x.fst)
      ((Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).app x.snd) (by
        dsimp [twoPullbackTransport, pullbackMap]
        have hα := α.composition f g x.fst
        have hβ := β.composition f g x.snd
        have hn := (H.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality x.iso.hom
        dsimp at hα hβ hn
        apply (cancel_mono ((β.naturality g).hom.app ((G.map f.toLoc).toFunctor.obj x.snd) ≫
          (H.map g.toLoc).toFunctor.map ((β.naturality f).hom.app x.snd))).mp
        simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
        rw [← hβ, Iso.inv_hom_id_app_assoc, hn]
        have hc := congrArg ((H.map g.toLoc).toFunctor.map) ((β.naturality f).inv_hom_id_app x.snd)
        simp only [Functor.map_comp, Functor.map_id] at hc
        rw [hc]
        dsimp only [Functor.comp_obj]
        rw [Category.comp_id, reassoc_of% hα.symm]))
    (by
      intro x y k
      apply CategoricalPullback.hom_ext
      · exact (F.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality k.fst
      · exact (G.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality k.snd)

/-- The fst component of transport along an equality of base arrows. -/
private theorem transportEqFirst {a b : B} {f g : a ⟶ b} (h : f = g)
    (x : TwoPullbackFiber F G H α β a) :
    ((eqToHom (congrArg (fun k => (twoPullbackTransport F G H α β k).toCatHom) h)).toNatTrans.app x).fst =
      (F.map₂ (eqToHom (congrArg (fun k : a ⟶ b => k.toLoc) h))).toNatTrans.app x.fst := by
  subst g
  simp [twoPullbackTransport]

/-- The snd component of transport along an equality of base arrows. -/
private theorem transportEqSecond {a b : B} {f g : a ⟶ b} (h : f = g)
    (x : TwoPullbackFiber F G H α β a) :
    ((eqToHom (congrArg (fun k => (twoPullbackTransport F G H α β k).toCatHom) h)).toNatTrans.app x).snd =
      (G.map₂ (eqToHom (congrArg (fun k : a ⟶ b => k.toLoc) h))).toNatTrans.app x.snd := by
  subst g
  simp [twoPullbackTransport]

/-- Constructions 8.8 and 8.11 give actual category-valued
pseudofunctors. Taking a product base handles coefficient/context
interchange with the same native coherence equations. -/
def twoPullbackFamily : Pseudofunctor (LocallyDiscrete B) Cat.{max v₁ v₂, max u₁ u₂ v₃} :=
  LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (TwoPullbackFiber F G H α β b))
    (fun f => Functor.toCatHom (twoPullbackTransport F G H α β f))
    (fun b => Cat.Hom.isoMk (twoPullbackUnit F G H α β b))
    (fun f g => Cat.Hom.isoMk (twoPullbackComposition F G H α β f g))
    (by
      intro a b c d f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply CategoricalPullback.hom_ext
      · rw [transportEqFirst F G H α β (Category.assoc f g h) x]
        exact congrArg (fun z => z.toNatTrans.app x.fst) (F.map₂_associator f.toLoc g.toLoc h.toLoc).symm
      · rw [transportEqSecond F G H α β (Category.assoc f g h) x]
        exact congrArg (fun z => z.toNatTrans.app x.snd) (G.map₂_associator f.toLoc g.toLoc h.toLoc).symm) (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply CategoricalPullback.hom_ext
      · rw [transportEqFirst F G H α β (Category.id_comp f) x]
        exact congrArg (fun z => z.toNatTrans.app x.fst) (F.map₂_left_unitor f.toLoc).symm
      · rw [transportEqSecond F G H α β (Category.id_comp f) x]
        exact congrArg (fun z => z.toNatTrans.app x.snd) (G.map₂_left_unitor f.toLoc).symm) (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply CategoricalPullback.hom_ext
      · rw [transportEqFirst F G H α β (Category.comp_id f) x]
        exact congrArg (fun z => z.toNatTrans.app x.fst) (F.map₂_right_unitor f.toLoc).symm
      · rw [transportEqSecond F G H α β (Category.comp_id f) x]
        exact congrArg (fun z => z.toNatTrans.app x.snd) (G.map₂_right_unitor f.toLoc).symm)

/-- The source projection is strongly natural, on all comparisons and
all three-stage transport coherence, rather than just on objects. -/
def twoPullbackFirstProjection :
    FamilyComparison (twoPullbackFamily F G H α β) F where
  app b := CategoricalPullback.π₁ _ _
  naturality f := Iso.refl _
  unit := by intros; apply Category.id_comp
  composition := by intros; dsimp; simp; rfl

/-- The other projection is also strongly natural. For Construction
8.8 it retains the fixed endpoint or the unique evaluation witness. -/
def twoPullbackSecondProjection :
    FamilyComparison (twoPullbackFamily F G H α β) G where
  app b := CategoricalPullback.π₂ _ _
  naturality f := Iso.refl _
  unit := by intros; apply Category.id_comp
  composition := by intros; dsimp; simp; rfl

/-- If the comparison fibers on both legs are groupoids, all two-fiber
products have exactly the required invertible comparison arrows. -/
theorem twoPullbackFiber_isGroupoid
    [∀ b : B, IsGroupoid (F.obj ⟨b⟩)]
    [∀ b : B, IsGroupoid (G.obj ⟨b⟩)] (b : B) :
    IsGroupoid (TwoPullbackFiber F G H α β b) := by
  infer_instance

/-- The two projections and the retained gluing isomorphism satisfy the
specified original equation at every coefficient/context fiber. -/
theorem twoPullbackTransport_gluing {a b : B} (f : a ⟶ b)
    (x : TwoPullbackFiber F G H α β a) :
    ((twoPullbackTransport F G H α β f).obj x).iso =
      (α.naturality f).app x.fst ≪≫
        (H.map f.toLoc).toFunctor.mapIso x.iso ≪≫
        ((β.naturality f).app x.snd).symm := rfl

end SHIGURE.ConstrainedChanges
