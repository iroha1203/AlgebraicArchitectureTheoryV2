import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullbackPseudofunctor
import Mathlib.CategoryTheory.Category.ULift

/-! # Transporting a change family along its fiberwise presentations

Corollary 8.9 constructs strict representatives fiberwise. Their base transport
evaluates, applies the original transport, and restores the target representative.
The same construction on mathlib's universe equivalences puts comparisons of
differently sized categories in one bicategory of categories.
-/

universe b h u v i j k l w

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type b} [Category.{h} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  (D : B → Cat.{j,i}) (e : ∀ a : B, D a ≌ F.obj ⟨a⟩)

/-- Base transport in the presentation, retaining the semantic transport. -/
def equivalentFiberMap {a b : B} (f : a ⟶ b) : D a ⥤ D b :=
  (e a).functor ⋙ (F.map f.toLoc).toFunctor ⋙ (e b).inverse

/-- The unit uses the original unit followed by the presentation unit. -/
def equivalentFiberUnit (a : B) :
    equivalentFiberMap F D e (𝟙 a) ≅ 𝟭 (D a) :=
  NatIso.ofComponents (fun x =>
    (e a).inverse.mapIso ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).app ((e a).functor.obj x)) ≪≫
      (e a).unitIso.symm.app x) (by
    intro A B f
    dsimp [equivalentFiberMap]
    rw [← Category.assoc, ← (e a).inverse.map_comp,
      (F.mapId (.mk a)).hom.toNatTrans.naturality,
      (e a).inverse.map_comp]
    simp only [Cat.Hom.id_toFunctor, Functor.id_map]
    rw [Category.assoc, Equivalence.unitInv_naturality]
    exact (Category.assoc _ _ _).symm)

/-- Inserting the counit at the intermediate fiber compares the two transports. -/
def equivalentFiberComposition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    equivalentFiberMap F D e (f ≫ g) ≅ equivalentFiberMap F D e f ⋙ equivalentFiberMap F D e g :=
  NatIso.ofComponents (fun x => (e c).inverse.mapIso
    ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).app ((e a).functor.obj x) ≪≫
      (F.map g.toLoc).toFunctor.mapIso ((e b).counitIso.symm.app
        ((F.map f.toLoc).toFunctor.obj ((e a).functor.obj x))))) (by
    intro A B h
    dsimp [equivalentFiberMap]
    simp only [← Functor.map_comp]
    congr 1
    rw [← Category.assoc,
      (F.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality,
      Category.assoc]
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Category.assoc]
    congr 1
    simp only [← Functor.map_comp]
    exact congrArg (F.map g.toLoc).toFunctor.map
      ((e b).counitIso.inv.naturality ((F.map f.toLoc).toFunctor.map ((e a).functor.map h))))

/-- Equality transport for the conjugated restriction functors. -/
private theorem equivalentMapEqToHom {X Y : B} {f g : X ⟶ Y} (h : f = g) (A : D X) :
    (eqToHom (congrArg (fun k : X ⟶ Y => (equivalentFiberMap F D e k).toCatHom) h)).toNatTrans.app A =
      (e Y).inverse.map
        ((F.map₂ (eqToHom (congrArg (fun k : X ⟶ Y => k.toLoc) h))).toNatTrans.app
          ((e X).functor.obj A)) := by
  subst g
  simp [equivalentFiberMap]

/-- The coherent presentation induced from the original unit and composition. -/
def equivalentFiberFamily : Pseudofunctor (LocallyDiscrete B) Cat.{j,i} :=
  LocallyDiscrete.mkPseudofunctor D
    (fun f => (equivalentFiberMap F D e f).toCatHom)
    (fun a => Cat.Hom.isoMk (equivalentFiberUnit F D e a))
    (fun f g => Cat.Hom.isoMk (equivalentFiberComposition F D e f g))
    (by
    intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    dsimp [equivalentFiberComposition, equivalentFiberMap]
    simp only [Category.id_comp, Equivalence.fun_inv_map, Functor.map_comp, Category.assoc]
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp, CategoryTheory.Equivalence.counitInv,
      CategoryTheory.Equivalence.counit, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    rw [equivalentMapEqToHom F D e (Category.assoc f g h) A]
    apply congrArg (e Z).inverse.map
    simp [Category.assoc]
    have hn := (F.mapComp g.toLoc h.toLoc).inv.toNatTrans.naturality
      ((e X).counitIso.inv.app ((F.map f.toLoc).toFunctor.obj ((e W).functor.obj A)))
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hn
    rw [reassoc_of% hn]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    change _ = (F.map₂ (α_ f.toLoc g.toLoc h.toLoc).hom).toNatTrans.app
      ((e W).functor.obj A)
    have hc := congrArg (fun t => t.toNatTrans.app ((e W).functor.obj A))
      (F.map₂_associator f.toLoc g.toLoc h.toLoc)
    simp) (by
    intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    dsimp [equivalentFiberComposition, equivalentFiberUnit, equivalentFiberMap]
    simp only [Category.comp_id, Equivalence.fun_inv_map, Functor.map_comp, Category.assoc]
    simp only [← Functor.map_comp, CategoryTheory.Equivalence.counitInv,
      CategoryTheory.Equivalence.counit, Iso.inv_hom_id_app_assoc]
    simp only [CategoryTheory.Equivalence.counitInv_functor_comp, Category.comp_id]
    rw [equivalentMapEqToHom F D e (Category.id_comp f) A]
    change _ = (e Y).inverse.map
      ((F.map₂ (λ_ f.toLoc).hom).toNatTrans.app ((e X).functor.obj A))
    have hc := congrArg (fun t => (e Y).inverse.map
      (t.toNatTrans.app ((e X).functor.obj A))) (F.map₂_left_unitor f.toLoc)
    simp) (by
    intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    dsimp [equivalentFiberComposition, equivalentFiberUnit, equivalentFiberMap]
    simp only [Category.comp_id, Functor.map_comp, Category.assoc]
    simp only [← Functor.map_comp_assoc]
    rw [(F.mapId (.mk Y)).hom.toNatTrans.naturality]
    simp only [Functor.map_comp, Category.assoc, CategoryTheory.Equivalence.inverse_counitInv_comp,
      Cat.Hom.id_toFunctor, Functor.id_map]
    rw [equivalentMapEqToHom F D e (Category.comp_id f) A]
    change _ = (e Y).inverse.map
      ((F.map₂ (ρ_ f.toLoc).hom).toNatTrans.app ((e X).functor.obj A))
    have hc := congrArg (fun t => (e Y).inverse.map
      (t.toNatTrans.app ((e X).functor.obj A))) (F.map₂_right_unitor f.toLoc)
    simp)

/-- Evaluation compares base transports by the counit at the target. -/
def equivalentFiberEvaluation : FamilyComparison (equivalentFiberFamily F D e) F where
  app a := (e a).functor
  naturality {a b} f := NatIso.ofComponents (fun x =>
    (e b).counitIso.app ((F.map f.toLoc).toFunctor.obj ((e a).functor.obj x))) (by
      intro x y k
      exact (e b).counitIso.hom.naturality ((F.map f.toLoc).toFunctor.map ((e a).functor.map k)))
  unit := by
    intro a x
    dsimp [equivalentFiberFamily, equivalentFiberUnit, equivalentFiberMap]
    cat_disch
  composition := by
    intro a b c f g x
    dsimp [equivalentFiberFamily, equivalentFiberComposition, equivalentFiberMap]
    simp [Equivalence.fun_inv_map, Equivalence.counit, Equivalence.counitInv, ← Functor.map_comp]

/-- Restoration compares transports by transporting the inverse source counit. -/
def equivalentFiberRestoration : FamilyComparison F (equivalentFiberFamily F D e) where
  app a := (e a).inverse
  naturality {a b} f := NatIso.ofComponents (fun x =>
    (e b).inverse.mapIso ((F.map f.toLoc).toFunctor.mapIso ((e a).counitIso.symm.app x))) (by
      intro x y k
      dsimp [equivalentFiberFamily, equivalentFiberMap]
      simp only [← Functor.map_comp]
      exact congrArg (e b).inverse.map (congrArg (F.map f.toLoc).toFunctor.map
        ((e a).counitIso.inv.naturality k)))
  unit := by
    intro a x
    dsimp [equivalentFiberFamily, equivalentFiberUnit, equivalentFiberMap]
    simp only [← Functor.map_comp_assoc]
    rw [(F.mapId ⟨a⟩).hom.toNatTrans.naturality]
    simp [Functor.map_comp, Category.assoc]
  composition := by
    intro a b c f g x
    dsimp [equivalentFiberFamily, equivalentFiberComposition, equivalentFiberMap]
    simp only [Functor.map_comp, Equivalence.fun_inv_map]
    simp only [← Functor.map_comp, Equivalence.counitInv, Equivalence.counit,
      Iso.inv_hom_id_app_assoc, Functor.id_obj]
    apply congrArg (e c).inverse.map
    rw [(F.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality_assoc]
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.map_comp]

variable {F} {G : Pseudofunctor (LocallyDiscrete B) Cat.{j,i}}
  {H : Pseudofunctor (LocallyDiscrete B) Cat.{l,k}}

/-- Composition of the actual naturality squares, at arbitrary universe levels. -/
def FamilyComparison.comp (α : FamilyComparison F G) (β : FamilyComparison G H) :
    FamilyComparison F H where
  app a := α.app a ⋙ β.app a
  naturality {a b} f := NatIso.ofComponents (fun x =>
    (β.app b).mapIso ((α.naturality f).app x) ≪≫ (β.naturality f).app ((α.app a).obj x)) (by
      intro x y k
      dsimp
      have hα := (α.naturality f).hom.naturality k
      have hβ := (β.naturality f).hom.naturality ((α.app a).map k)
      dsimp at hα hβ
      rw [← Category.assoc, ← Functor.map_comp, hα, Functor.map_comp, Category.assoc, hβ, Category.assoc])
  unit := by
    intro a x
    dsimp
    have ha := α.unit a x
    have hb := β.unit a ((α.app a).obj x)
    dsimp at ha hb
    rw [Category.assoc, hb, ← Functor.map_comp, ha]
  composition := by
    intro a b c f g x
    dsimp
    have nat := (β.naturality g).hom.naturality ((α.naturality f).hom.app x)
    dsimp at nat
    have ha := α.composition f g x
    have hb := β.composition f g ((α.app a).obj x)
    dsimp at ha hb
    rw [Category.assoc, hb, ← Category.assoc, ← Functor.map_comp, ha]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% nat]

/-- Lift both Hom and object universes through mathlib's actual AsSmall equivalence. -/
def asSmallFiberFamily.{z,b₀,h₀,v₀,u₀} {Base : Type b₀} [Category.{h₀} Base]
    (F : Pseudofunctor (LocallyDiscrete Base) Cat.{v₀,u₀}) :
    Pseudofunctor (LocallyDiscrete Base) Cat.{max z v₀ u₀,max z v₀ u₀} :=
  equivalentFiberFamily F (fun a => Cat.of (AsSmall.{z} (F.obj ⟨a⟩))) (fun _ => AsSmall.equiv.symm)

/-- Every comparison between differently sized fibers gives a native strong
transformation after lifting both through their canonical universe equivalences. -/
def FamilyComparison.asSmallStrong (α : FamilyComparison F G) :
    Pseudofunctor.StrongTrans
      (asSmallFiberFamily.{max i j} F) (asSmallFiberFamily.{max u v} G) :=
  let source := equivalentFiberEvaluation F
    (fun a => Cat.of (AsSmall.{max i j} (F.obj ⟨a⟩))) (fun _ => AsSmall.equiv.symm)
  let target := equivalentFiberRestoration G
    (fun a => Cat.of (AsSmall.{max u v} (G.obj ⟨a⟩))) (fun _ => AsSmall.equiv.symm)
  ((source.comp α).comp target).toStrong

/-- Reading a lifted component back in the original fiber recovers the
original functor, on both objects and all comparison arrows. -/
theorem FamilyComparison.asSmallStrong_component (α : FamilyComparison F G) (a : B) :
    AsSmall.up ⋙ (α.asSmallStrong.app ⟨a⟩).toFunctor ⋙ AsSmall.down = α.app a := by
  rfl

end SHIGURE.ConstrainedChanges
