import Formal.SHIGURE.Part2.Quotient.SchemeSmoothness
import Formal.SHIGURE.Part2.Schemes.FppfDescentData
import Formal.SHIGURE.Part2.Schemes.FppfSubcanonical
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! # Scheme and algebraic-space geometry of groupoid pseudofunctors

Chapter 6.4 uses all-scheme pseudofunctors, actual invertible comma
2-fibers, native scheme smoothness, and étale equivalence-relation
presentations of fppf sheaves.

## Implementation notes

Small sets are lifted once into the universe of realization fibers.
The full subcategory of invertible comma comparisons retains the actual
2-pullback data. Coordinate calculations are separated from pseudofunctor
coherence to keep nested pullback comparisons small.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section

universe u v

/-- The universe lift retains the uniqueness of arrows of a discrete category. -/
private instance liftedDiscrete_hom_subsingleton {A : Type u}
    (a b : ULift.{u+1} (Discrete A)) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (a.down ⟶ b.down))

/-- Equality of arrows may be used without unfolding a lifted discrete target. -/
private theorem liftedDiscrete_hom_ext {A : Type u}
    {a b : ULift.{u+1} (Discrete A)} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim _ _

/-- Componentwise isomorphisms on a lifted discrete source are automatically natural. -/
private def liftedDiscreteNatIso {A : Type u} {C : Type*} [Category C]
    {F G : ULift.{u+1} (Discrete A) ⥤ C}
    (e : ∀ a, F.obj a ≅ G.obj a) : F ≅ G :=
  NatIso.ofComponents e (by
    intro a b f
    have hab : a = b := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f))
    subst b
    have hf : f = 𝟙 a := Subsingleton.elim _ _
    subst f
    simp)

/-- Common universe for realization groupoids on all test schemes in 6.4. -/
abbrev SchemePF := Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u,u+1}

/-- The category over one test scheme; the base is not restricted to affines. -/
abbrev Fiber (F : SchemePF.{u}) (T : Scheme.{u}) := F.obj (.mk (op T))

/-- Naturality in 2-morphisms is automatic on the locally discrete all-scheme base. -/
private theorem locallyDiscreteStrongNaturality (F G : SchemePF.{u})
    (app : ∀ a, F.obj a ⟶ G.obj a)
    (naturality : ∀ {a b} (k : a ⟶ b), F.map k ≫ app b ⟶ app a ≫ G.map k)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} {k l : a ⟶ b} (η : k ⟶ l) :
    Bicategory.whiskerRight (F.map₂ η) (app b) ≫ naturality l =
      naturality k ≫ Bicategory.whiskerLeft (app a) (G.map₂ η) := by
  obtain rfl := obj_ext_of_isDiscrete η
  have hη : η = 𝟙 k := Subsingleton.elim _ _
  subst η
  simp only [PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- Embed small sets as large discrete categories to share the actual
realization-fiber universes in Chapter 6.4. -/
def liftedDiscrete : Type u ⥤ Cat.{u,u+1} where
  obj A := Cat.of (ULift.{u+1} (Discrete A))
  map f := (ULift.downFunctor ⋙ Discrete.functor (Discrete.mk ∘ f) ⋙ ULift.upFunctor).toCatHom
  map_id A := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (h_obj := fun _ => rfl) ?_
    exact fun _ _ _ => liftedDiscrete_hom_ext _ _
  map_comp f g := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (h_obj := fun _ => rfl) ?_
    exact fun _ _ _ => liftedDiscrete_hom_ext _ _

/-- The lifted Yoneda presheaf in a category with small homs. -/
private def liftedYoneda {C : Type*} [Category.{u} C] (X : C) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u,u+1} :=
  ((yoneda.obj X) ⋙ liftedDiscrete).toPseudoFunctor'

/-- The actual functor of points of a scheme, viewed as a groupoid
pseudofunctor by the discrete-category embedding. -/
def representedScheme (X : Scheme.{u}) : SchemePF.{u} :=
  ((yoneda.obj X) ⋙ liftedDiscrete).toPseudoFunctor'

/-- A represented scheme has discrete groupoid fibers on every test scheme. -/
theorem representedScheme_isGroupoid (X T : Scheme.{u}) :
    IsGroupoid (Fiber (representedScheme X) T) := by
  change IsGroupoid (ULift.{u+1} (Discrete (T ⟶ X)))
  refine ⟨fun {a b} f => ?_⟩
  have h : a = b := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f))
  subst b
  have hf : f = 𝟙 a := Subsingleton.elim _ _
  subst f
  infer_instance

/-- A scheme morphism induces the strong transformation of its functors
of points; its components postcompose the actual test morphisms. -/
def representedSchemeMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (representedScheme X).StrongTrans (representedScheme Y) where
  app a := liftedDiscrete.map ((yoneda.map f).app a.as)
  naturality {a b} g := eqToIso (by
    change liftedDiscrete.map ((yoneda.obj X).map g.as) ≫
        liftedDiscrete.map ((yoneda.map f).app b.as) =
      liftedDiscrete.map ((yoneda.map f).app a.as) ≫
        liftedDiscrete.map ((yoneda.obj Y).map g.as)
    rw [← liftedDiscrete.map_comp, ← liftedDiscrete.map_comp,
      (yoneda.map f).naturality])
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact liftedDiscrete_hom_ext _ _
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact liftedDiscrete_hom_ext _ _
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact liftedDiscrete_hom_ext _ _

/-- The coherence of point evaluation only uses the category laws of the base. -/
private def liftedYonedaPoint {C : Type*} [Category.{u} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u,u+1})
    {T : C} (x : F.obj (.mk (op T))) : (liftedYoneda T).StrongTrans F where
  app a := (ULift.downFunctor ⋙ Discrete.functor
    (fun (f : unop a.as ⟶ T) => (F.map f.op.toLoc).toFunctor.obj x)).toCatHom
  naturality g := Cat.Hom.isoMk (liftedDiscreteNatIso
    (fun a => (Cat.Hom.toNatIso (F.mapComp a.down.as.op.toLoc g)).app x))
  naturality_naturality {a b} {k l} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 k := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext a
    have h := (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
      (F.map₂_right_unitor a.down.as.op.toLoc)) x).symm
    simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
      PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.eqToHom_app] at h
    simp [liftedDiscreteNatIso, liftedYoneda, liftedDiscrete]
    simpa using h
  naturality_comp {a b c} f g := by
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext a
    have ht :
        (ULift.downFunctor ⋙ Discrete.functor
          (fun (h : unop c.as ⟶ T) => (F.map h.op.toLoc).toFunctor.obj x)).map
            (((liftedYoneda T).mapComp f g).hom.toNatTrans.app a) =
          (F.map₂ (Bicategory.associator a.down.as.op.toLoc f g).inv).toNatTrans.app x := by
      simp only [liftedYoneda, CategoryTheory.Functor.toPseudoFunctor'_mapComp,
        eqToIso.hom, Cat.eqToHom_app, eqToHom_map,
        Bicategory.Strict.associator_eqToIso, eqToIso.inv,
        PrelaxFunctor.map₂_eqToHom]
    have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
      (F.mapComp_assoc_right_hom a.down.as.op.toLoc f g)) x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, eqToHom_refl, Category.comp_id] at h
    simp only [liftedDiscreteNatIso, Cat.Hom.isoMk, Cat.Hom.toNatIso,
      NatIso.ofComponents, Iso.app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
      Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app,
      eqToHom_refl, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.toCatHom, CategoryTheory.NatTrans.toCatHom₂]
    rw [ht]
    exact h

/-- An object of a groupoid pseudofunctor gives its 2-Yoneda test map. -/
@[simps!] def schemePoint (F : SchemePF.{u}) {T : Scheme.{u}} (x : Fiber F T) :
    (representedScheme T).StrongTrans F where
  app a := (ULift.downFunctor ⋙ Discrete.functor
    (fun (f : unop a.as ⟶ T) => (F.map f.op.toLoc).toFunctor.obj x)).toCatHom
  naturality g := Cat.Hom.isoMk (liftedDiscreteNatIso
    (fun a => (Cat.Hom.toNatIso (F.mapComp a.down.as.op.toLoc g)).app x))
  naturality_naturality η := (liftedYonedaPoint F x).naturality_naturality η
  naturality_id a := (liftedYonedaPoint F x).naturality_id a
  naturality_comp f g := (liftedYonedaPoint F x).naturality_comp f g

/-- Iso-comma keeps only invertible comparison arrows even when the
common target is not a groupoid. This is the actual 2-pullback category. -/
abbrev IsoComma {A B C : Type*} [Category A] [Category B] [Category C]
    (L : A ⥤ C) (R : B ⥤ C) :=
  (show ObjectProperty (Comma L R) from fun x => IsIso x.hom).FullSubcategory

/-- Construct comma-valued natural comparisons over abstract functors, before specialization. -/
@[simps! hom_app_hom_left hom_app_hom_right inv_app_hom_left inv_app_hom_right]
private def isoCommaNatIso {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    {L : A ⥤ C} {R : B ⥤ C} (P Q : D ⥤ IsoComma L R)
    (el : ∀ x, (P.obj x).obj.left ≅ (Q.obj x).obj.left)
    (er : ∀ x, (P.obj x).obj.right ≅ (Q.obj x).obj.right)
    (comm : ∀ x, L.map (el x).hom ≫ (Q.obj x).obj.hom = (P.obj x).obj.hom ≫ R.map (er x).hom)
    (nl : ∀ {x y} (v : x ⟶ y), (P.map v).hom.left ≫ (el y).hom =
      (el x).hom ≫ (Q.map v).hom.left)
    (nr : ∀ {x y} (v : x ⟶ y), (P.map v).hom.right ≫ (er y).hom =
      (er x).hom ≫ (Q.map v).hom.right) : P ≅ Q :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _ (Comma.isoMk (el x) (er x) (comm x))) (by
    intro x y v
    apply ObjectProperty.hom_ext
    exact Comma.hom_ext _ _ (nl v) (nr v))

private theorem comp_id_eq_id_comp {C : Type*} [Category C] {X Y : C} (v : X ⟶ Y) :
    v ≫ 𝟙 Y = 𝟙 X ≫ v :=
  (Category.comp_id v).trans (Category.id_comp v).symm

/-- Composition of two commuting squares is proved over abstract arrows before comma data. -/
private theorem isoCommaPaste_square {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ C) (R : B ⥤ C) (H : D ⥤ B)
    {a a' : A} {b b' : B} {d d' : D}
    (α : L.obj a ⟶ R.obj b) (α' : L.obj a' ⟶ R.obj b')
    (β : b ⟶ H.obj d) (β' : b' ⟶ H.obj d')
    (ma : a ⟶ a') (mb : b ⟶ b') (md : d ⟶ d')
    (hα : L.map ma ≫ α' = α ≫ R.map mb)
    (hβ : mb ≫ β' = β ≫ H.map md) :
    L.map ma ≫ (α' ≫ R.map β') = (α ≫ R.map β) ≫ R.map (H.map md) := by
  calc
    _ = (L.map ma ≫ α') ≫ R.map β' := (Category.assoc _ _ _).symm
    _ = (α ≫ R.map mb) ≫ R.map β' := congrArg (fun z => z ≫ R.map β') hα
    _ = α ≫ R.map (mb ≫ β') := by rw [R.map_comp, Category.assoc]
    _ = α ≫ R.map (β ≫ H.map md) := congrArg (fun z => α ≫ R.map z) hβ
    _ = _ := by rw [R.map_comp, Category.assoc]

/-- Pasting two invertible comma comparisons eliminates the middle object. -/
@[simps! obj_obj_left obj_obj_right obj_obj_hom map_hom_left map_hom_right] private def isoCommaPaste {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ C) (R : B ⥤ C) (H : D ⥤ B) :
    IsoComma ((show ObjectProperty (Comma L R) from fun x => IsIso x.hom).ι ⋙ Comma.snd L R) H ⥤ IsoComma L (H ⋙ R) where
  obj x :=
    { obj :=
        { left := x.obj.left.obj.left
          right := x.obj.right
          hom := x.obj.left.obj.hom ≫ R.map x.obj.hom }
      property := by
        haveI : IsIso x.obj.left.obj.hom := x.obj.left.property
        haveI : IsIso x.obj.hom := x.property
        infer_instance }
  map {x y} p := ObjectProperty.homMk
    { left := p.hom.left.hom.left
      right := p.hom.right
      w := isoCommaPaste_square L R H x.obj.left.obj.hom y.obj.left.obj.hom
        x.obj.hom y.obj.hom p.hom.left.hom.left p.hom.left.hom.right p.hom.right
        p.hom.left.hom.w p.hom.w }
  map_id x := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> rfl
  map_comp p q := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> rfl

/-- The inverse to pasting puts the final comparison in the first comma object. -/
@[simps! obj_obj_left_obj_left obj_obj_left_obj_right obj_obj_left_obj_hom obj_obj_right obj_obj_hom map_hom_left_hom_left map_hom_left_hom_right map_hom_right] private def isoCommaUnpaste {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ C) (R : B ⥤ C) (H : D ⥤ B) :
    IsoComma L (H ⋙ R) ⥤ IsoComma ((show ObjectProperty (Comma L R) from fun x => IsIso x.hom).ι ⋙ Comma.snd L R) H where
  obj x :=
    { obj :=
        { left := ⟨⟨x.obj.left, H.obj x.obj.right, x.obj.hom⟩, x.property⟩
          right := x.obj.right
          hom := 𝟙 _ }
      property := by infer_instance }
  map p := ObjectProperty.homMk
    { left := ObjectProperty.homMk
        { left := p.hom.left
          right := H.map p.hom.right
          w := p.hom.w }
      right := p.hom.right
      w := by simp }
  map_id x := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · apply ObjectProperty.hom_ext
      apply Comma.hom_ext
      · rfl
      · exact H.map_id _
    · rfl
  map_comp p q := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · apply ObjectProperty.hom_ext
      apply Comma.hom_ext
      · rfl
      · exact H.map_comp _ _
    · rfl

/-- The middle comparison is invertible, so pasting is a categorical equivalence. -/
@[simps! unitIso_hom_app_hom_left_hom_left unitIso_hom_app_hom_left_hom_right unitIso_hom_app_hom_right counitIso_hom_app_hom_left counitIso_hom_app_hom_right] private def isoCommaPastingEquivalence {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ C) (R : B ⥤ C) (H : D ⥤ B) :
    IsoComma ((show ObjectProperty (Comma L R) from fun x => IsIso x.hom).ι ⋙ Comma.snd L R) H ≌ IsoComma L (H ⋙ R) where
  functor := isoCommaPaste L R H
  inverse := isoCommaUnpaste L R H
  unitIso := NatIso.ofComponents (fun x => by
    haveI : IsIso x.obj.hom := x.property
    exact ObjectProperty.isoMk _ (Comma.isoMk
      (ObjectProperty.isoMk _ (Comma.isoMk (Iso.refl _) (asIso x.obj.hom) (by
        change L.map (𝟙 _) ≫ (x.obj.left.obj.hom ≫ R.map x.obj.hom) =
          x.obj.left.obj.hom ≫ R.map x.obj.hom
        simp only [CategoryTheory.Functor.map_id, Category.id_comp])))
      (Iso.refl _) (by
        change x.obj.hom ≫ 𝟙 _ = x.obj.hom ≫ H.map (𝟙 _)
        simp only [CategoryTheory.Functor.map_id]))) (by
        intro x y p
        apply ObjectProperty.hom_ext
        apply Comma.hom_ext
        · apply ObjectProperty.hom_ext
          apply Comma.hom_ext
          · change p.hom.left.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ p.hom.left.hom.left
            simp only [Category.comp_id, Category.id_comp]
          · exact p.hom.w
        · change p.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ p.hom.right
          simp only [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun x => ObjectProperty.isoMk _
    (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
      change L.map (𝟙 _) ≫ x.obj.hom =
        (x.obj.hom ≫ R.map (𝟙 _)) ≫ (H ⋙ R).map (𝟙 _)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (Category.comp_id x.obj.hom).symm.trans
        (Category.comp_id (x.obj.hom ≫ 𝟙 _)).symm))) (by
        intro x y p
        apply ObjectProperty.hom_ext
        apply Comma.hom_ext
        · change p.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ p.hom.left
          simp only [Category.comp_id, Category.id_comp]
        · change p.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ p.hom.right
          simp only [Category.comp_id, Category.id_comp])
  functor_unitIso_comp x := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> change (𝟙 _) ≫ 𝟙 _ = 𝟙 _ <;> simp only [Category.id_comp]

/-- Pullback in the iso-comma category uses both strong naturality comparisons. -/
private def twoFiberMap {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) :
    IsoComma (f.app a).toFunctor (g.app a).toFunctor ⥤
      IsoComma (f.app b).toFunctor (g.app b).toFunctor :=
  (show ObjectProperty (Comma (f.app b).toFunctor (g.app b).toFunctor)
    from fun x => IsIso x.hom).lift
    (ObjectProperty.ι _ ⋙ Comma.map (f.naturality k).hom.toNatTrans
      (g.naturality k).inv.toNatTrans) (by
        intro x
        letI : IsIso x.obj.hom := x.property
        change IsIso ((f.naturality k).hom.toNatTrans.app x.obj.left ≫
          (H.map k).toFunctor.map x.obj.hom ≫
            (g.naturality k).inv.toNatTrans.app x.obj.right)
        infer_instance)

/-- The iso-comma identity comparison retains the comparisons of both factors. -/
private def twoFiberMapId {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) : twoFiberMap f g (𝟙 a) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _
    (Comma.isoMk ((Cat.Hom.toNatIso (F.mapId a)).app x.obj.left)
      ((Cat.Hom.toNatIso (G.mapId a)).app x.obj.right) (by
        change (f.app a).toFunctor.map ((F.mapId a).hom.toNatTrans.app x.obj.left) ≫
            x.obj.hom =
          ((f.naturality (𝟙 a)).hom.toNatTrans.app x.obj.left ≫
            (H.map (𝟙 a)).toFunctor.map x.obj.hom ≫
              (g.naturality (𝟙 a)).inv.toNatTrans.app x.obj.right) ≫
                (g.app a).toFunctor.map ((G.mapId a).hom.toNatTrans.app x.obj.right)
        rw [f.naturality_id_hom, g.naturality_id_inv]
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.leftUnitor_hom_app, Cat.leftUnitor_inv_app, Cat.rightUnitor_hom_app,
          Cat.rightUnitor_inv_app, Category.id_comp, eqToHom_refl]
        simp only [Category.assoc]
        rw [(H.mapId a).hom.toNatTrans.naturality_assoc x.obj.hom]
        simp [← CategoryTheory.Functor.map_comp]))) (by
    intro x y p
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · exact (F.mapId a).hom.toNatTrans.naturality p.hom.left
    · exact (G.mapId a).hom.toNatTrans.naturality p.hom.right)

/-- Composition in the iso-comma pullback uses the comparisons of both factors. -/
private def twoFiberMapComp {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b c : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) (l : b ⟶ c) :
    twoFiberMap f g (k ≫ l) ≅ twoFiberMap f g k ⋙ twoFiberMap f g l :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _
    (Comma.isoMk ((Cat.Hom.toNatIso (F.mapComp k l)).app x.obj.left)
      ((Cat.Hom.toNatIso (G.mapComp k l)).app x.obj.right) (by
        change (f.app c).toFunctor.map ((F.mapComp k l).hom.toNatTrans.app x.obj.left) ≫
            ((f.naturality l).hom.toNatTrans.app ((F.map k).toFunctor.obj x.obj.left) ≫
              (H.map l).toFunctor.map ((f.naturality k).hom.toNatTrans.app x.obj.left ≫
                (H.map k).toFunctor.map x.obj.hom ≫
                  (g.naturality k).inv.toNatTrans.app x.obj.right) ≫
                    (g.naturality l).inv.toNatTrans.app ((G.map k).toFunctor.obj x.obj.right)) =
          ((f.naturality (k ≫ l)).hom.toNatTrans.app x.obj.left ≫
            (H.map (k ≫ l)).toFunctor.map x.obj.hom ≫
              (g.naturality (k ≫ l)).inv.toNatTrans.app x.obj.right) ≫
                (g.app c).toFunctor.map ((G.mapComp k l).hom.toNatTrans.app x.obj.right)
        rw [f.naturality_comp_hom, g.naturality_comp_inv]
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
          Category.id_comp, CategoryTheory.Functor.map_comp,
          Category.assoc]
        rw [(H.mapComp k l).hom.toNatTrans.naturality_assoc x.obj.hom]
        simp [← CategoryTheory.Functor.map_comp]))) (by
    intro x y p
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · exact (F.mapComp k l).hom.toNatTrans.naturality p.hom.left
    · exact (G.mapComp k l).hom.toNatTrans.naturality p.hom.right)

/-- Projection of equality transports in the iso-comma category. -/
@[simp] private theorem isoComma_eqToHom_left
    {A B C : Type*} [Category A] [Category B] [Category C]
    {L : A ⥤ C} {R : B ⥤ C} {x y : IsoComma L R} (h : x = y) :
    (eqToHom h).hom.left = eqToHom (congrArg (fun z => z.obj.left) h) := by
  subst h
  rfl

/-- Projection of equality transports in the iso-comma category. -/
@[simp] private theorem isoComma_eqToHom_right
    {A B C : Type*} [Category A] [Category B] [Category C]
    {L : A ⥤ C} {R : B ⥤ C} {x y : IsoComma L R} (h : x = y) :
    (eqToHom h).hom.right = eqToHom (congrArg (fun z => z.obj.right) h) := by
  subst h
  rfl

/-- The fiberwise iso-comma construction supplies the actual 2-fiber
product, retaining invertibility of its comparison arrows as data. -/
def twoFiberProduct {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) : SchemePF.{u} := by
  refine pseudofunctorOfIsLocallyDiscrete
    (fun a => Cat.of (IsoComma (f.app a).toFunctor (g.app a).toFunctor))
    (fun k => (twoFiberMap f g k).toCatHom)
    (fun a => Cat.Hom.isoMk (twoFiberMapId f g a))
    (fun k l => Cat.Hom.isoMk (twoFiberMapComp f g k l)) ?_ ?_ ?_
  · intro a b c d k l m
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
        (F.map₂_associator k l m)) x.obj.left
      simpa [-Pseudofunctor.map₂_associator, twoFiberMap, twoFiberMapComp,
        Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app] using h.symm
    · have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
        (G.map₂_associator k l m)) x.obj.right
      simpa [-Pseudofunctor.map₂_associator, twoFiberMap, twoFiberMapComp,
        Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app] using h.symm
  · intro a b k
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
        (F.map₂_left_unitor k)) x.obj.left
      simpa [-Pseudofunctor.map₂_left_unitor, twoFiberMap, twoFiberMapComp, twoFiberMapId,
        Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app] using h.symm
    · have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
        (G.map₂_left_unitor k)) x.obj.right
      simpa [-Pseudofunctor.map₂_left_unitor, twoFiberMap, twoFiberMapComp, twoFiberMapId,
        Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app] using h.symm
  · intro a b k
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
        (F.map₂_right_unitor k)) x.obj.left
      simpa [-Pseudofunctor.map₂_right_unitor, twoFiberMap, twoFiberMapComp, twoFiberMapId,
        Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app] using h.symm
    · have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
        (G.map₂_right_unitor k)) x.obj.right
      simpa [-Pseudofunctor.map₂_right_unitor, twoFiberMap, twoFiberMapComp, twoFiberMapId,
        Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
        Cat.eqToHom_app] using h.symm

/-- Semantic connection of the 2-fiber construction to its iso-comma
category, rather than equality of objects in a strict categorical fiber. -/
def twoFiberProductFiber {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (T : Scheme.{u}) :
    Fiber (twoFiberProduct f g) T ≌
      IsoComma (f.app (.mk (op T))).toFunctor (g.app (.mk (op T))).toFunctor :=
  CategoryTheory.Equivalence.refl

/-- Compute pullback functors without expanding pseudofunctor coherence proofs. -/
private theorem twoFiberProduct_map {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) :
    (twoFiberProduct f g).map k = (twoFiberMap f g k).toCatHom := rfl

/-- Compute identity comparisons without expanding pseudofunctor coherence proofs. -/
private theorem twoFiberProduct_mapId {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (twoFiberProduct f g).mapId a = Cat.Hom.isoMk (twoFiberMapId f g a) := rfl

/-- Compute composition comparisons without expanding pseudofunctor coherence proofs. -/
private theorem twoFiberProduct_mapComp {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b c : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) (l : b ⟶ c) :
    (twoFiberProduct f g).mapComp k l = Cat.Hom.isoMk (twoFiberMapComp f g k l) := rfl

/-- Terminal coordinate of a pullback functor, for calculations in nested 2-fibers. -/
@[simp] private theorem twoFiberProduct_obj_left {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b)
    (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).map k).toFunctor.obj x).obj.left =
      (F.map k).toFunctor.obj x.obj.left := rfl

/-- The right coordinate of an object follows the original right pullback functor. -/
@[simp] private theorem twoFiberProduct_obj_right {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b)
    (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).map k).toFunctor.obj x).obj.right =
      (G.map k).toFunctor.obj x.obj.right := rfl

/-- The comparison arrow in a pulled-back object uses both original naturality isomorphisms. -/
@[simp] private theorem twoFiberProduct_obj_hom {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b)
    (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).map k).toFunctor.obj x).obj.hom =
      (f.naturality k).hom.toNatTrans.app x.obj.left ≫
        (H.map k).toFunctor.map x.obj.hom ≫
          (g.naturality k).inv.toNatTrans.app x.obj.right := rfl

/-- The left coordinate of a pulled-back arrow is its original functorial image. -/
@[simp] private theorem twoFiberProduct_map_left {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b)
    {x y : (twoFiberProduct f g).obj a} (p : x ⟶ y) :
    (((twoFiberProduct f g).map k).toFunctor.map p).hom.left =
      (F.map k).toFunctor.map p.hom.left := rfl

/-- The second terminal coordinate of a pullback functor. -/
@[simp] private theorem twoFiberProduct_map_right {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b)
    {x y : (twoFiberProduct f g).obj a} (p : x ⟶ y) :
    (((twoFiberProduct f g).map k).toFunctor.map p).hom.right =
      (G.map k).toFunctor.map p.hom.right := rfl

/-- Terminal coordinate of the identity comparison in a 2-fiber. -/
@[simp] private theorem twoFiberProduct_mapId_left {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).mapId a).hom.toNatTrans.app x).hom.left =
      (F.mapId a).hom.toNatTrans.app x.obj.left := rfl

/-- The second terminal coordinate of the identity comparison. -/
@[simp] private theorem twoFiberProduct_mapId_right {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).mapId a).hom.toNatTrans.app x).hom.right =
      (G.mapId a).hom.toNatTrans.app x.obj.right := rfl

/-- Terminal coordinate of the composition comparison in a 2-fiber. -/
@[simp] private theorem twoFiberProduct_mapComp_left {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b c : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) (l : b ⟶ c)
    (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).mapComp k l).hom.toNatTrans.app x).hom.left =
      (F.mapComp k l).hom.toNatTrans.app x.obj.left := rfl

/-- The second terminal coordinate of the composition comparison. -/
@[simp] private theorem twoFiberProduct_mapComp_right {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b c : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) (l : b ⟶ c)
    (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).mapComp k l).hom.toNatTrans.app x).hom.right =
      (G.mapComp k l).hom.toNatTrans.app x.obj.right := rfl

/-- Composition is computed in the first coordinate without unfolding the fiber category. -/
@[simp] private theorem twoFiberProduct_comp_left {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (a : LocallyDiscrete (Scheme.{u})ᵒᵖ)
    {x y z : (twoFiberProduct f g).obj a} (p : x ⟶ y) (q : y ⟶ z) :
    (p ≫ q).hom.left = p.hom.left ≫ q.hom.left := rfl

/-- Composition is computed in the second coordinate. -/
@[simp] private theorem twoFiberProduct_comp_right {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (a : LocallyDiscrete (Scheme.{u})ᵒᵖ)
    {x y z : (twoFiberProduct f g).obj a} (p : x ⟶ y) (q : y ⟶ z) :
    (p ≫ q).hom.right = p.hom.right ≫ q.hom.right := rfl

/-- The projection to the second factor of an actual 2-fiber product. -/
@[simps!] def twoFiberProjection₂ {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) :
    (twoFiberProduct f g).StrongTrans G where
  app a := (ObjectProperty.ι _ ⋙ Comma.snd (f.app a).toFunctor (g.app a).toFunctor).toCatHom
  naturality k := Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _))
  naturality_naturality {a b} {k l} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 k := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    simp [twoFiberProduct, twoFiberMapId]
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    simp [twoFiberProduct, twoFiberMapComp]

/-- The projection to the first factor of the actual iso-comma 2-fiber. -/
@[simps!] def twoFiberProjection₁ {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) :
    (twoFiberProduct f g).StrongTrans F where
  app a := (ObjectProperty.ι _ ⋙ Comma.fst (f.app a).toFunctor (g.app a).toFunctor).toCatHom
  naturality k := Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _))
  naturality_naturality {a b} {k l} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 k := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    simp [twoFiberProduct, twoFiberMapId]
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    simp [twoFiberProduct, twoFiberMapComp]

/-- Compute components of composed transformations without expanding their coherence data. -/
@[simp] private theorem strongTrans_vcomp_app {F G H : SchemePF.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (Pseudofunctor.StrongTrans.vcomp f g).app a = f.app a ≫ g.app a := rfl

/-- A composition comparison is computed once over abstract functors to `Cat`. -/
@[simp] private theorem strongTrans_vcomp_hom_app {F G H : SchemePF.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) (x : F.obj a) :
    ((Pseudofunctor.StrongTrans.vcomp f g).naturality k).hom.toNatTrans.app x =
      (g.app b).toFunctor.map ((f.naturality k).hom.toNatTrans.app x) ≫
        (g.naturality k).hom.toNatTrans.app ((f.app a).toFunctor.obj x) := by
  dsimp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
    Pseudofunctor.StrongTrans.toOplax, Pseudofunctor.toOplax, Oplax.StrongTrans.vcomp,
    Oplax.StrongTrans.mkOfOplax, Oplax.StrongTrans.toOplax, Iso.trans, Iso.symm,
    Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
  simp only [Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
    Cat.associator_inv_app,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Category.id_comp _

/-- The inverse composition comparison is computed over the same abstract functors. -/
@[simp] private theorem strongTrans_vcomp_inv_app {F G H : SchemePF.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) (x : F.obj a) :
    ((Pseudofunctor.StrongTrans.vcomp f g).naturality k).inv.toNatTrans.app x =
      (g.naturality k).inv.toNatTrans.app ((f.app a).toFunctor.obj x) ≫
        (g.app b).toFunctor.map ((f.naturality k).inv.toNatTrans.app x) := by
  dsimp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
    Pseudofunctor.StrongTrans.toOplax, Pseudofunctor.toOplax, Oplax.StrongTrans.vcomp,
    Oplax.StrongTrans.mkOfOplax, Oplax.StrongTrans.toOplax, Iso.trans, Iso.symm,
    Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
  simp only [Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
    Cat.associator_inv_app,
    eqToHom_refl, Category.comp_id]
  exact congrArg (fun z => z ≫ (g.app b).toFunctor.map
    ((f.naturality k).inv.toNatTrans.app x))
    (Category.id_comp ((g.naturality k).inv.toNatTrans.app ((f.app a).toFunctor.obj x)))

/-- The component functor of the actual pasting comparison. -/
@[simps! toFunctor_obj_obj_left toFunctor_obj_obj_right toFunctor_obj_obj_hom toFunctor_map_hom_left toFunctor_map_hom_right] private def twoFiberPasteApp {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (twoFiberProduct (twoFiberProjection₂ f g) h).obj a ⟶ (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g)).obj a :=
  { toFunctor := isoCommaPaste (f.app a).toFunctor (g.app a).toFunctor (h.app a).toFunctor }

/-- The naturality comparison is built before the strong transformation coherence. -/
@[simps! hom_toNatTrans_app_hom_left hom_toNatTrans_app_hom_right inv_toNatTrans_app_hom_left inv_toNatTrans_app_hom_right] private def twoFiberPasteNat {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) :
    (twoFiberProduct (twoFiberProjection₂ f g) h).map k ≫ twoFiberPasteApp f g h b ≅
      twoFiberPasteApp f g h a ≫ (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g)).map k :=
  Cat.Hom.isoMk (isoCommaNatIso _ _
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) (by
      intro x
      change (f.app b).toFunctor.map (𝟙 _) ≫
          ((f.naturality k).hom.toNatTrans.app x.obj.left.obj.left ≫
            (H.map k).toFunctor.map (x.obj.left.obj.hom ≫ (g.app a).toFunctor.map x.obj.hom) ≫
              ((Pseudofunctor.StrongTrans.vcomp h g).naturality k).inv.toNatTrans.app x.obj.right) =
        (((f.naturality k).hom.toNatTrans.app x.obj.left.obj.left ≫
          (H.map k).toFunctor.map x.obj.left.obj.hom ≫
            (g.naturality k).inv.toNatTrans.app x.obj.left.obj.right) ≫
              (g.app b).toFunctor.map (𝟙 _ ≫ (G.map k).toFunctor.map x.obj.hom ≫
                (h.naturality k).inv.toNatTrans.app x.obj.right)) ≫
                  ((Pseudofunctor.StrongTrans.vcomp h g).app b).toFunctor.map (𝟙 _)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp,
        CategoryTheory.Functor.map_comp, strongTrans_vcomp_inv_app, strongTrans_vcomp_app, Category.assoc]
      have he := (g.naturality k).inv.toNatTrans.naturality x.obj.hom
      change (H.map k).toFunctor.map ((g.app a).toFunctor.map x.obj.hom) ≫
          (g.naturality k).inv.toNatTrans.app ((h.app a).toFunctor.obj x.obj.right) =
        (g.naturality k).inv.toNatTrans.app x.obj.left.obj.right ≫
          (g.app b).toFunctor.map ((G.map k).toFunctor.map x.obj.hom) at he
      have hh := congrArg (fun z => (f.naturality k).hom.toNatTrans.app x.obj.left.obj.left ≫
          (H.map k).toFunctor.map x.obj.left.obj.hom ≫ z ≫
            (g.app b).toFunctor.map ((h.naturality k).inv.toNatTrans.app x.obj.right)) he
      simp only [Category.assoc] at hh
      have hid := (Category.comp_id
        ((g.app b).toFunctor.map ((h.naturality k).inv.toNatTrans.app x.obj.right))).symm
      exact hh.trans (congrArg (fun z =>
        (f.naturality k).hom.toNatTrans.app x.obj.left.obj.left ≫
          (H.map k).toFunctor.map x.obj.left.obj.hom ≫
            (g.naturality k).inv.toNatTrans.app x.obj.left.obj.right ≫
              (g.app b).toFunctor.map ((G.map k).toFunctor.map x.obj.hom) ≫ z) hid))
    (fun _ => comp_id_eq_id_comp _) (fun _ => comp_id_eq_id_comp _))

/-- Pasting the two invertible comparison arrows is pseudonatural in every test scheme. -/
@[simps app naturality] private def twoFiberPaste {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G) :
    (twoFiberProduct (twoFiberProjection₂ f g) h).StrongTrans
      (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g)) where
  app := twoFiberPasteApp f g h
  naturality := twoFiberPasteNat f g h
  naturality_naturality {a b} {k l} η :=
    locallyDiscreteStrongNaturality (twoFiberProduct (twoFiberProjection₂ f g) h) (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g))
      (twoFiberPasteApp f g h) (fun k => (twoFiberPasteNat f g h k).hom) η
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      twoFiberPasteApp_toFunctor_obj_obj_left, twoFiberPasteApp_toFunctor_obj_obj_right, twoFiberPasteApp_toFunctor_map_hom_left,
      twoFiberPasteApp_toFunctor_map_hom_right, twoFiberPasteNat_hom_toNatTrans_app_hom_left, twoFiberPasteNat_hom_toNatTrans_app_hom_right,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, twoFiberProduct_mapId_left,
      twoFiberProduct_mapId_right, twoFiberProduct_obj_left, twoFiberProduct_comp_left,
      twoFiberProduct_comp_right, eqToHom_refl, Category.comp_id] <;> exact Category.id_comp _
  naturality_comp {a b c} k l := by
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      twoFiberPasteApp_toFunctor_obj_obj_left, twoFiberPasteApp_toFunctor_obj_obj_right, twoFiberPasteApp_toFunctor_map_hom_left,
      twoFiberPasteApp_toFunctor_map_hom_right, twoFiberPasteNat_hom_toNatTrans_app_hom_left, twoFiberPasteNat_hom_toNatTrans_app_hom_right,
      Cat.associator_hom_app, Cat.associator_inv_app, twoFiberProduct_mapComp_left,
      twoFiberProduct_mapComp_right, twoFiberProduct_map_left, twoFiberProduct_map_right,
      twoFiberProduct_obj_left, twoFiberProduct_obj_right, twoFiberProduct_comp_left,
      twoFiberProduct_comp_right, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    · change (𝟙 _) ≫ (F.mapComp k l).hom.toNatTrans.app x.obj.left.obj.left =
        (F.mapComp k l).hom.toNatTrans.app x.obj.left.obj.left ≫ (𝟙 _) ≫
          (F.map l).toFunctor.map (𝟙 ((F.map k).toFunctor.obj x.obj.left.obj.left))
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · change (𝟙 _) ≫ (K.mapComp k l).hom.toNatTrans.app x.obj.right =
        (K.mapComp k l).hom.toNatTrans.app x.obj.right ≫ (𝟙 _) ≫
          (K.map l).toFunctor.map (𝟙 ((K.map k).toFunctor.obj x.obj.right))
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (Category.comp_id _).symm

/-- The component functor of the actual pasting comparison. -/
@[simps! toFunctor_obj_obj_left_obj_left toFunctor_obj_obj_left_obj_right toFunctor_obj_obj_left_obj_hom toFunctor_obj_obj_right toFunctor_obj_obj_hom toFunctor_map_hom_left_hom_left toFunctor_map_hom_left_hom_right toFunctor_map_hom_right] private def twoFiberUnpasteApp {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g)).obj a ⟶ (twoFiberProduct (twoFiberProjection₂ f g) h).obj a :=
  { toFunctor := isoCommaUnpaste (f.app a).toFunctor (g.app a).toFunctor (h.app a).toFunctor }

/-- A comparison in a nested comma category is specified by its three coordinates. -/
@[simps! hom_app_hom_left_hom_left hom_app_hom_left_hom_right hom_app_hom_right
  inv_app_hom_left_hom_left inv_app_hom_left_hom_right inv_app_hom_right]
private def nestedCommaNatIso {A B C D E : Type*}
    [Category A] [Category B] [Category C] [Category D] [Category E]
    {L : A ⥤ C} {R : B ⥤ C} {H : D ⥤ B}
    (P Q : E ⥤ IsoComma ((show ObjectProperty (Comma L R) from fun z => IsIso z.hom).ι ⋙
      Comma.snd L R) H)
    (l : ∀ x, (P.obj x).obj.left.obj.left ≅ (Q.obj x).obj.left.obj.left)
    (m : ∀ x, (P.obj x).obj.left.obj.right ≅ (Q.obj x).obj.left.obj.right)
    (r : ∀ x, (P.obj x).obj.right ≅ (Q.obj x).obj.right)
    (inner : ∀ x, L.map (l x).hom ≫ (Q.obj x).obj.left.obj.hom =
      (P.obj x).obj.left.obj.hom ≫ R.map (m x).hom)
    (outer : ∀ x, (m x).hom ≫ (Q.obj x).obj.hom = (P.obj x).obj.hom ≫ H.map (r x).hom)
    (nl : ∀ {x y} (v : x ⟶ y), (P.map v).hom.left.hom.left ≫ (l y).hom =
      (l x).hom ≫ (Q.map v).hom.left.hom.left)
    (nm : ∀ {x y} (v : x ⟶ y), (P.map v).hom.left.hom.right ≫ (m y).hom =
      (m x).hom ≫ (Q.map v).hom.left.hom.right)
    (nr : ∀ {x y} (v : x ⟶ y), (P.map v).hom.right ≫ (r y).hom =
      (r x).hom ≫ (Q.map v).hom.right) : P ≅ Q :=
  isoCommaNatIso P Q (fun x => ObjectProperty.isoMk _ (Comma.isoMk (l x) (m x) (inner x)))
    r outer (fun v => ObjectProperty.hom_ext _ (Comma.hom_ext _ _ (nl v) (nm v))) nr

/-- The naturality comparison is built before the strong transformation coherence. -/
@[simps! hom_toNatTrans_app_hom_left_hom_left hom_toNatTrans_app_hom_left_hom_right hom_toNatTrans_app_hom_right inv_toNatTrans_app_hom_left_hom_left inv_toNatTrans_app_hom_left_hom_right inv_toNatTrans_app_hom_right] private def twoFiberUnpasteNat {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) :
    (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g)).map k ≫ twoFiberUnpasteApp f g h b ≅
      twoFiberUnpasteApp f g h a ≫ (twoFiberProduct (twoFiberProjection₂ f g) h).map k :=
  Cat.Hom.isoMk (nestedCommaNatIso _ _ (fun _ => Iso.refl _)
    (fun x => (Cat.Hom.toNatIso (h.naturality k)).app x.obj.right) (fun _ => Iso.refl _)
    (by
      intro x
      change (f.app b).toFunctor.map (𝟙 _) ≫
          ((f.naturality k).hom.toNatTrans.app x.obj.left ≫
            (H.map k).toFunctor.map x.obj.hom ≫
              (g.naturality k).inv.toNatTrans.app ((h.app a).toFunctor.obj x.obj.right)) =
        ((f.naturality k).hom.toNatTrans.app x.obj.left ≫
          (H.map k).toFunctor.map x.obj.hom ≫
            ((Pseudofunctor.StrongTrans.vcomp h g).naturality k).inv.toNatTrans.app x.obj.right) ≫
              (g.app b).toFunctor.map ((h.naturality k).hom.toNatTrans.app x.obj.right)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, strongTrans_vcomp_inv_app,
        Category.assoc, ← CategoryTheory.Functor.map_comp,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      have hm := (g.app b).toFunctor.map_id
        ((h.app a ≫ G.map k).toFunctor.obj x.obj.right)
      have hi := (Category.comp_id ((g.naturality k).inv.toNatTrans.app
        ((h.app a).toFunctor.obj x.obj.right))).symm
      exact congrArg (fun z => (f.naturality k).hom.toNatTrans.app x.obj.left ≫
        (H.map k).toFunctor.map x.obj.hom ≫ z)
        (hi.trans (congrArg (fun z => (g.naturality k).inv.toNatTrans.app
          ((h.app a).toFunctor.obj x.obj.right) ≫ z) hm.symm)))
    (by
      intro x
      change (h.naturality k).hom.toNatTrans.app x.obj.right ≫
          (𝟙 _ ≫ (G.map k).toFunctor.map (𝟙 _) ≫
            (h.naturality k).inv.toNatTrans.app x.obj.right) =
        𝟙 _ ≫ (h.app b).toFunctor.map (𝟙 _)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (congrArg (fun z => (h.naturality k).hom.toNatTrans.app x.obj.right ≫ z)
        (Category.id_comp ((h.naturality k).inv.toNatTrans.app x.obj.right))).trans
          (Cat.Hom.hom_inv_id_toNatTrans_app (h.naturality k) x.obj.right))
    (fun _ => comp_id_eq_id_comp _)
    (fun v => (h.naturality k).hom.toNatTrans.naturality v.hom.right)
    (fun _ => comp_id_eq_id_comp _))

/-- Inserting the final object and its identity comparison reverses pseudonatural pasting. -/
@[simps app naturality] private def twoFiberUnpaste {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G) :
    (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g)).StrongTrans
      (twoFiberProduct (twoFiberProjection₂ f g) h) where
  app := twoFiberUnpasteApp f g h
  naturality := twoFiberUnpasteNat f g h
  naturality_naturality {a b} {k l} η :=
    locallyDiscreteStrongNaturality (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g)) (twoFiberProduct (twoFiberProjection₂ f g) h)
      (twoFiberUnpasteApp f g h) (fun k => (twoFiberUnpasteNat f g h k).hom) η
  naturality_id a := by
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · apply ObjectProperty.hom_ext
      apply Comma.hom_ext
      · simp []
      · have hn := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
          (h.naturality_id a)) x.obj.right
        simpa [-Pseudofunctor.StrongTrans.naturality_id,
          twoFiberMapId] using hn
    · simp []
  naturality_comp {a b c} k l := by
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · apply ObjectProperty.hom_ext
      apply Comma.hom_ext
      · simp []
      · have hn := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
          (h.naturality_comp k l)) x.obj.right
        simpa [-Pseudofunctor.StrongTrans.naturality_comp,
          twoFiberMapComp] using hn
    · simp []

/-- An invertible modification between strong transformations, with the
hom-category specified explicitly to retain the intended 2-categorical type. -/
abbrev TransIso {F G : SchemePF.{u}} (f g : F.StrongTrans G) :=
  @CategoryTheory.Iso (F ⟶ G) (Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)) f g

/-- The fiberwise unit of comma pasting is a modification of pseudofunctors. -/
private def twoFiberPastingUnit {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G) :
    TransIso (𝟙 (twoFiberProduct (twoFiberProjection₂ f g) h))
      (Pseudofunctor.StrongTrans.vcomp (twoFiberPaste f g h) (twoFiberUnpaste f g h)) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (isoCommaPastingEquivalence (f.app a).toFunctor (g.app a).toFunctor
      (h.app a).toFunctor).unitIso) (by
        intro a b k
        apply Cat.Hom₂.ext
        apply CategoryTheory.NatTrans.ext
        funext x
        apply ObjectProperty.hom_ext
        apply Comma.hom_ext
        · apply ObjectProperty.hom_ext
          apply Comma.hom_ext <;>
            simp [Category.assoc]
        · simp)

/-- The fiberwise counit of comma pasting is a modification of pseudofunctors. -/
private def twoFiberPastingCounit {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G) :
    TransIso (Pseudofunctor.StrongTrans.vcomp (twoFiberUnpaste f g h) (twoFiberPaste f g h))
      (𝟙 (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g))) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (isoCommaPastingEquivalence (f.app a).toFunctor (g.app a).toFunctor
      (h.app a).toFunctor).counitIso) (by
        intro a b k
        apply Cat.Hom₂.ext
        apply CategoryTheory.NatTrans.ext
        funext x
        apply ObjectProperty.hom_ext
        apply Comma.hom_ext <;>
          simp)

/-- The direct 2-fiber and the iterated 2-fiber are equivalent pseudofunctors. -/
private def twoFiberPastingEquivalence {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G) :
    Bicategory.Equivalence (twoFiberProduct f (Pseudofunctor.StrongTrans.vcomp h g))
      (twoFiberProduct (twoFiberProjection₂ f g) h) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (twoFiberPastingCounit f g h).symm
    (twoFiberPastingUnit f g h).symm

/-- The product and diagonal used to test representability in 6.4. -/
def product (F G : SchemePF.{u}) : SchemePF.{u} where
  obj a := Cat.of (F.obj a × G.obj a)
  map f := ((F.map f).toFunctor.prod (G.map f).toFunctor).toCatHom
  map₂ η := ((F.map₂ η).toNatTrans.prod (G.map₂ η).toNatTrans).toCatHom₂
  mapId a := Cat.Hom.isoMk (NatIso.prod (Cat.Hom.toNatIso (F.mapId a))
    (Cat.Hom.toNatIso (G.mapId a)))
  mapComp f g := Cat.Hom.isoMk (NatIso.prod (Cat.Hom.toNatIso (F.mapComp f g))
    (Cat.Hom.toNatIso (G.mapComp f g)))
  map₂_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact Prod.ext
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (F.map₂_id _)) x.1)
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (G.map₂_id _)) x.2)
  map₂_comp := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact Prod.ext
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (F.map₂_comp _ _)) x.1)
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (G.map₂_comp _ _)) x.2)
  map₂_whisker_left := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact Prod.ext
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (F.map₂_whisker_left _ _)) x.1)
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (G.map₂_whisker_left _ _)) x.2)
  map₂_whisker_right := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact Prod.ext
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (F.map₂_whisker_right _ _)) x.1)
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (G.map₂_whisker_right _ _)) x.2)
  map₂_associator := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact Prod.ext
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (F.map₂_associator _ _ _)) x.1)
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (G.map₂_associator _ _ _)) x.2)
  map₂_left_unitor := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact Prod.ext
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (F.map₂_left_unitor _)) x.1)
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (G.map₂_left_unitor _)) x.2)
  map₂_right_unitor := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact Prod.ext
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (F.map₂_right_unitor _)) x.1)
      (CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans (G.map₂_right_unitor _)) x.2)

/-- The product construction has the actual product category as each fiber. -/
def productFiber (F G : SchemePF.{u}) (T : Scheme.{u}) :
    Fiber (product F G) T ≌ Fiber F T × Fiber G T :=
  CategoryTheory.Equivalence.refl

/-- The actual diagonal functor sends an object and its arrows to the
corresponding pairs; it is not a separate representability certificate. -/
def diagonal (F : SchemePF.{u}) : F.StrongTrans (product F F) where
  app a := (CategoryTheory.Functor.diag (F.obj a)).toCatHom
  naturality f := Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _))
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply Prod.ext <;> simp [product]
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply Prod.ext <;> simp [product]
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply Prod.ext <;> simp [product]

/-- The diagonal acts as the native diagonal functor on each actual fiber. -/
def diagonalFiber (F : SchemePF.{u}) (T : Scheme.{u}) :
    ((diagonal F).app (.mk (op T))).toFunctor ⋙ (productFiber F F T).functor ≅
      Functor.diag (Fiber F T) :=
  (CategoryTheory.Functor.diag (Fiber F T)).rightUnitor

/-- The pasting equivalence retains the actual projection to the last factor. -/
private def twoFiberUnpasteOver {F G H K : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : K.StrongTrans G) :
    TransIso (Pseudofunctor.StrongTrans.vcomp (twoFiberUnpaste f g h)
      (twoFiberProjection₂ (twoFiberProjection₂ f g) h))
      (twoFiberProjection₂ f (Pseudofunctor.StrongTrans.vcomp h g)) :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => eqToIso rfl) (by
    intro a b k
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    simp)

/-- An invertible modification evaluates to an invertible comparison of component functors. -/
private def transIsoApp {F G : SchemePF.{u}} {f g : F.StrongTrans G}
    (e : TransIso f g) (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) : f.app a ≅ g.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun z : Pseudofunctor.StrongTrans.Hom f f => z.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun z : Pseudofunctor.StrongTrans.Hom g g => z.as.app a) e.inv_hom_id

/-- Evaluation commutes with reversing an invertible modification. -/
@[simp] private theorem transIsoApp_symm {F G : SchemePF.{u}} {f g : F.StrongTrans G}
    (e : TransIso f g) (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    transIsoApp e.symm a = (transIsoApp e a).symm := rfl

/-- An isomorphism of right legs transports an invertible comma comparison. -/
@[simps! obj_obj_left obj_obj_right obj_obj_hom map_hom_left map_hom_right] private def isoCommaRightMap {A B C : Type*} [Category A] [Category B] [Category C]
    (L : A ⥤ C) {R S : B ⥤ C} (e : R ≅ S) : IsoComma L R ⥤ IsoComma L S :=
  (show ObjectProperty (Comma L S) from fun x => IsIso x.hom).lift
    ((show ObjectProperty (Comma L R) from fun x => IsIso x.hom).ι ⋙
      Comma.mapRight L e.hom) (by
        intro x
        haveI : IsIso x.obj.hom := x.property
        change IsIso (x.obj.hom ≫ e.hom.app x.obj.right)
        infer_instance)

/-- Component of transport by an invertible modification of the right leg. -/
@[simps! toFunctor_obj_obj_left toFunctor_obj_obj_right toFunctor_obj_obj_hom toFunctor_map_hom_left toFunctor_map_hom_right]
private def twoFiberLegApp {F G H : SchemePF.{u}} (f : F.StrongTrans H)
    {g h : G.StrongTrans H} (e : TransIso g h)
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) : (twoFiberProduct f g).obj a ⟶ (twoFiberProduct f h).obj a :=
  (isoCommaRightMap (f.app a).toFunctor (Cat.Hom.toNatIso (transIsoApp e a))).toCatHom

/-- Naturality comparison for transport of the invertible right comparison. -/
@[simps! hom_toNatTrans_app_hom_left hom_toNatTrans_app_hom_right]
private def twoFiberLegNat {F G H : SchemePF.{u}} (f : F.StrongTrans H)
    {g h : G.StrongTrans H} (e : TransIso g h)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b) :
    (twoFiberProduct f g).map k ≫ twoFiberLegApp f e b ≅
      twoFiberLegApp f e a ≫ (twoFiberProduct f h).map k :=
  Cat.Hom.isoMk (isoCommaNatIso _ _ (fun _ => Iso.refl _) (fun _ => Iso.refl _) (by
    intro x
    have he := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
      (e.hom.as.naturality k)) x.obj.right
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at he
    have he' := congrArg (fun z =>
      (g.naturality k).inv.toNatTrans.app x.obj.right ≫ z ≫
        (h.naturality k).inv.toNatTrans.app x.obj.right) he
    simp only [Category.assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id] at he'
    change (f.app b).toFunctor.map (𝟙 _) ≫
      ((f.naturality k).hom.toNatTrans.app x.obj.left ≫
        (H.map k).toFunctor.map (x.obj.hom ≫ (e.hom.as.app a).toNatTrans.app x.obj.right) ≫
          (h.naturality k).inv.toNatTrans.app x.obj.right) =
      (((f.naturality k).hom.toNatTrans.app x.obj.left ≫
        (H.map k).toFunctor.map x.obj.hom ≫
          (g.naturality k).inv.toNatTrans.app x.obj.right) ≫
            (e.hom.as.app b).toNatTrans.app ((G.map k).toFunctor.obj x.obj.right)) ≫
              (h.app b).toFunctor.map (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc]
    exact congrArg (fun z => (f.naturality k).hom.toNatTrans.app x.obj.left ≫
      (H.map k).toFunctor.map x.obj.hom ≫ z) he'.symm) (fun _ => comp_id_eq_id_comp _)
    (fun _ => comp_id_eq_id_comp _))

/-- A modification of the right leg induces the corresponding transformation of 2-fibers. -/
@[simps app naturality] private def twoFiberLegMap {F G H : SchemePF.{u}} (f : F.StrongTrans H)
    {g h : G.StrongTrans H} (e : TransIso g h) :
    (twoFiberProduct f g).StrongTrans (twoFiberProduct f h) where
  app := twoFiberLegApp f e
  naturality := twoFiberLegNat f e
  naturality_naturality {a b} {k l} η :=
    locallyDiscreteStrongNaturality (twoFiberProduct f g) (twoFiberProduct f h)
      (twoFiberLegApp f e) (fun k => (twoFiberLegNat f e k).hom) η
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> simp []
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> simp []

/-- Reversing the leg modification reverses its action on actual invertible comparisons. -/
private def twoFiberLegUnit {F G H : SchemePF.{u}} (f : F.StrongTrans H)
    {g h : G.StrongTrans H} (e : TransIso g h) :
    (𝟙 (twoFiberProduct f g)) ≅ Pseudofunctor.StrongTrans.vcomp
      (twoFiberLegMap f e) (twoFiberLegMap f e.symm) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (isoCommaNatIso _ _ (fun _ => Iso.refl _) (fun _ => Iso.refl _) (by
      intro x
      simp [Category.assoc])
      (fun _ => comp_id_eq_id_comp _) (fun _ => comp_id_eq_id_comp _))) (by
        intro a b k
        apply Cat.Hom₂.ext
        apply CategoryTheory.NatTrans.ext
        funext x
        apply ObjectProperty.hom_ext
        apply Comma.hom_ext <;> simp)

/-- Isomorphic right legs have equivalent actual 2-fiber products. -/
private def twoFiberLegEquivalence {F G H : SchemePF.{u}} (f : F.StrongTrans H)
    {g h : G.StrongTrans H} (e : TransIso g h) :
    Bicategory.Equivalence (twoFiberProduct f g) (twoFiberProduct f h) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (twoFiberLegUnit f e)
    (twoFiberLegUnit f e.symm).symm

/-- Right-leg transport leaves the projection to the unchanged source intact. -/
private def twoFiberLegOver {F G H : SchemePF.{u}} (f : F.StrongTrans H)
    {g h : G.StrongTrans H} (e : TransIso g h) :
    TransIso (Pseudofunctor.StrongTrans.vcomp (twoFiberLegMap f e) (twoFiberProjection₂ f h))
      (twoFiberProjection₂ f g) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (NatIso.ofComponents (fun _ => Iso.refl _))) (by
      intro a b k
      apply Cat.Hom₂.ext
      apply CategoryTheory.NatTrans.ext
      funext x
      simp)

/-- The 2-Yoneda test map is compatible with every strong transformation. -/
private def schemePointCompIso {F G : SchemePF.{u}} (f : F.StrongTrans G)
    {T : Scheme.{u}} (x : Fiber F T) :
    TransIso (Pseudofunctor.StrongTrans.vcomp (schemePoint F x) f)
      (schemePoint G ((f.app (.mk (op T))).toFunctor.obj x)) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (liftedDiscreteNatIso (fun h =>
      (Cat.Hom.toNatIso (f.naturality h.down.as.op.toLoc)).app x))) (by
        intro a b k
        apply Cat.Hom₂.ext
        apply CategoryTheory.NatTrans.ext
        funext h
        have hn := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
          (f.naturality_comp h.down.as.op.toLoc k)) x
        simpa [-Pseudofunctor.StrongTrans.naturality_comp,
          liftedDiscreteNatIso] using hn)

/-- Composition of actual bicategorical equivalences keeps their specified comparison arrows. -/
private def schemePFEquivalenceTrans {F G H : SchemePF.{u}}
    (e : Bicategory.Equivalence F G) (d : Bicategory.Equivalence G H) :
    Bicategory.Equivalence F H :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := e.hom ≫ d.hom) (g := d.inv ≫ e.inv)
    (e.unit ≪≫ Bicategory.whiskerLeftIso e.hom
      ((Bicategory.leftUnitor e.inv).symm ≪≫ Bicategory.whiskerRightIso d.unit e.inv ≪≫
        Bicategory.associator d.hom d.inv e.inv) ≪≫
      (Bicategory.associator e.hom d.hom (d.inv ≫ e.inv)).symm)
    (Bicategory.associator d.inv e.inv (e.hom ≫ d.hom) ≪≫
      Bicategory.whiskerLeftIso d.inv
        ((Bicategory.associator e.inv e.hom d.hom).symm ≪≫
          Bicategory.whiskerRightIso e.counit d.hom ≪≫ Bicategory.leftUnitor d.hom) ≪≫
      d.counit)

/-- The map underlying a transformation of represented functors is its value at the identity. -/
private def transToMap {X Y : Scheme.{u}}
    (f : (representedScheme X).StrongTrans (representedScheme Y)) : X ⟶ Y :=
  ((f.app (.mk (op X))).toFunctor.obj ⟨⟨𝟙 X⟩⟩).down.as

/-- Naturality identifies every component of a represented transformation with postcomposition. -/
private theorem trans_obj {X Y S : Scheme.{u}}
    (f : (representedScheme X).StrongTrans (representedScheme Y)) (h : S ⟶ X) :
    ((f.app (.mk (op S))).toFunctor.obj ⟨⟨h⟩⟩).down.as = h ≫ transToMap f := by
  have e := Discrete.eq_of_hom
    ((f.naturality h.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 X⟩⟩)
  simpa [representedScheme, liftedDiscrete, transToMap] using e

/-- Evaluation of represented transformations respects vertical composition. -/
private theorem transToMap_comp {X Y Z : Scheme.{u}}
    (f : (representedScheme X).StrongTrans (representedScheme Y))
    (g : (representedScheme Y).StrongTrans (representedScheme Z)) :
    transToMap (Pseudofunctor.StrongTrans.vcomp f g) = transToMap f ≫ transToMap g :=
  trans_obj g (transToMap f)

/-- Modifications between discrete represented targets induce equality of the underlying maps. -/
private theorem transToMap_eq_of_iso {X Y : Scheme.{u}}
    {f g : (representedScheme X).StrongTrans (representedScheme Y)} (e : TransIso f g) :
    transToMap f = transToMap g :=
  Discrete.eq_of_hom ((e.hom.as.app (.mk (op X))).toNatTrans.app ⟨⟨𝟙 X⟩⟩)

/-- Evaluation of the represented identity is the native scheme identity. -/
private theorem transToMap_id (X : Scheme.{u}) :
    transToMap (𝟙 (representedScheme X)) = 𝟙 X := rfl

/-- Evaluation recovers the original scheme map from its functor of points. -/
private theorem transToMap_representedSchemeMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    transToMap (representedSchemeMap f) = f := by
  simp [transToMap, representedSchemeMap, liftedDiscrete]

/-- A scheme represents a groupoid-valued family over the test scheme T.
The equivalence and projection modification identify the entire 2-fiber. -/
structure SchemeRepresentationOver {T : Scheme.{u}} (H : SchemePF.{u})
    (q : H.StrongTrans (representedScheme T)) where
  total : Scheme.{u}
  projection : total ⟶ T
  equivalence : Bicategory.Equivalence (representedScheme total) H
  over : equivalence.hom ≫ q ≅ representedSchemeMap projection

/-- Transport an actual scheme representation through an equivalence over the same test scheme. -/
private def transportSchemeRepresentation {T : Scheme.{u}} {H K : SchemePF.{u}}
    {q : H.StrongTrans (representedScheme T)}
    (P : MorphismProperty Scheme.{u}) (r : SchemeRepresentationOver H q) (hr : P r.projection)
    (e : Bicategory.Equivalence H K)
    (p : K.StrongTrans (representedScheme T)) (over : TransIso (e.hom ≫ p) q) :
    { s : SchemeRepresentationOver K p // P s.projection } :=
  ⟨{ total := r.total
     projection := r.projection
     equivalence := schemePFEquivalenceTrans r.equivalence e
     over := Bicategory.associator r.equivalence.hom e.hom p ≪≫
       Bicategory.whiskerLeftIso r.equivalence.hom over ≪≫ r.over }, hr⟩

open Bicategory

/-- Two scheme representations of the same 2-fiber are isomorphic
over their test scheme, by the 2-Yoneda comparison. -/
def SchemeRepresentationOver.iso {T : Scheme.{u}} {H : SchemePF.{u}}
    {q : H.StrongTrans (representedScheme T)}
    (r s : SchemeRepresentationOver H q) : Over.mk r.projection ≅ Over.mk s.projection := by
  let f := r.equivalence.hom ≫ s.equivalence.inv
  let g := s.equivalence.hom ≫ r.equivalence.inv
  have hf : TransIso (f ≫ g) (𝟙 (representedScheme r.total)) :=
    (α_ r.equivalence.hom s.equivalence.inv
      (s.equivalence.hom ≫ r.equivalence.inv)) ≪≫
    whiskerLeftIso r.equivalence.hom
      (α_ s.equivalence.inv s.equivalence.hom r.equivalence.inv).symm ≪≫
    whiskerLeftIso r.equivalence.hom
      (whiskerRightIso s.equivalence.counit r.equivalence.inv) ≪≫
    whiskerLeftIso r.equivalence.hom (λ_ r.equivalence.inv) ≪≫
    r.equivalence.unit.symm
  have hg : TransIso (g ≫ f) (𝟙 (representedScheme s.total)) :=
    (α_ s.equivalence.hom r.equivalence.inv
      (r.equivalence.hom ≫ s.equivalence.inv)) ≪≫
    whiskerLeftIso s.equivalence.hom
      (α_ r.equivalence.inv r.equivalence.hom s.equivalence.inv).symm ≪≫
    whiskerLeftIso s.equivalence.hom
      (whiskerRightIso r.equivalence.counit s.equivalence.inv) ≪≫
    whiskerLeftIso s.equivalence.hom (λ_ s.equivalence.inv) ≪≫
    s.equivalence.unit.symm
  let e : r.total ≅ s.total :=
    { hom := transToMap f
      inv := transToMap g
      hom_inv_id := by
        rw [← transToMap_comp]
        exact (transToMap_eq_of_iso hf).trans (transToMap_id r.total)
      inv_hom_id := by
        rw [← transToMap_comp]
        exact (transToMap_eq_of_iso hg).trans (transToMap_id s.total) }
  refine Over.isoMk e ?_
  have ho : TransIso (f ≫ representedSchemeMap s.projection)
      (representedSchemeMap r.projection) :=
    whiskerLeftIso f s.over.symm ≪≫
    (α_ r.equivalence.hom s.equivalence.inv (s.equivalence.hom ≫ q)) ≪≫
    whiskerLeftIso r.equivalence.hom
      (α_ s.equivalence.inv s.equivalence.hom q).symm ≪≫
    whiskerLeftIso r.equivalence.hom
      (whiskerRightIso s.equivalence.counit q) ≪≫
    whiskerLeftIso r.equivalence.hom (Pseudofunctor.StrongTrans.leftUnitor q) ≪≫ r.over
  change transToMap f ≫ s.projection = r.projection
  calc
    _ = transToMap (Pseudofunctor.StrongTrans.vcomp f
        (representedSchemeMap s.projection)) := by
      rw [transToMap_comp, transToMap_representedSchemeMap]
    _ = transToMap (representedSchemeMap r.projection) := transToMap_eq_of_iso ho
    _ = r.projection := transToMap_representedSchemeMap _

/-- Representability in Chapter 6.4 quantifies over every test scheme and
object, and requires its full 2-fiber to be a scheme functor of points. -/
def RepresentableBySchemes {F G : SchemePF.{u}} (f : F.StrongTrans G) : Prop :=
  ∀ (T : Scheme.{u}) (x : Fiber G T), Nonempty (SchemeRepresentationOver
    (twoFiberProduct f (schemePoint G x)) (twoFiberProjection₂ f (schemePoint G x)))

/-- Transport a native scheme morphism property to all scheme-represented
2-fibers. This is the smoothness convention in Chapter 6.4. -/
def SchemeMorphProperty {F G : SchemePF.{u}} (f : F.StrongTrans G)
    (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ (T : Scheme.{u}) (x : Fiber G T),
    ∃ r : SchemeRepresentationOver (twoFiberProduct f (schemePoint G x))
      (twoFiberProjection₂ f (schemePoint G x)), P r.projection

/-- Native mathlib smoothness on each represented test fiber. -/
abbrev RepresentablySmooth {F G : SchemePF.{u}} (f : F.StrongTrans G) : Prop :=
  SchemeMorphProperty f @AlgebraicGeometry.Smooth

/-- Native point-surjectivity on each represented test fiber. -/
abbrev RepresentablySurjective {F G : SchemePF.{u}} (f : F.StrongTrans G) : Prop :=
  SchemeMorphProperty f @AlgebraicGeometry.Surjective

/-- Pasting and the actual 2-Yoneda comparison identify the base-changed test fiber over T. -/
private def baseChangeSchemeRepresentation {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) {T : Scheme.{u}} (x : Fiber G T)
    (P : MorphismProperty Scheme.{u}) (r : SchemeRepresentationOver
      (twoFiberProduct f (schemePoint H ((g.app (.mk (op T))).toFunctor.obj x)))
      (twoFiberProjection₂ f (schemePoint H ((g.app (.mk (op T))).toFunctor.obj x)))) (hr : P r.projection) :
    { s : SchemeRepresentationOver (twoFiberProduct (twoFiberProjection₂ f g) (schemePoint G x))
      (twoFiberProjection₂ (twoFiberProjection₂ f g) (schemePoint G x)) // P s.projection } := by
  let h := schemePoint G x
  let η := schemePointCompIso g x
  let r' := transportSchemeRepresentation P r hr (twoFiberLegEquivalence f η.symm)
    (twoFiberProjection₂ f (Pseudofunctor.StrongTrans.vcomp h g))
    (twoFiberLegOver f η.symm)
  exact transportSchemeRepresentation P r'.1 r'.2 (twoFiberPastingEquivalence f g h)
    (twoFiberProjection₂ (twoFiberProjection₂ f g) h) (twoFiberUnpasteOver f g h)

/-- Scheme representability is stable under arbitrary 2-base change. -/
theorem representableBySchemes_baseChange {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : RepresentableBySchemes f) :
    RepresentableBySchemes (twoFiberProjection₂ f g) := by
  intro T x
  obtain ⟨r⟩ := h T ((g.app (.mk (op T))).toFunctor.obj x)
  exact ⟨(baseChangeSchemeRepresentation f g x ⊤ r trivial).1⟩

/-- The transported test fiber uses exactly the original projection, for any property. -/
private theorem schemeMorphProperty_baseChange {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (P : MorphismProperty Scheme.{u})
    (h : SchemeMorphProperty f P) : SchemeMorphProperty (twoFiberProjection₂ f g) P := by
  intro T x
  obtain ⟨r, hr⟩ := h T ((g.app (.mk (op T))).toFunctor.obj x)
  obtain ⟨s, hs⟩ := baseChangeSchemeRepresentation f g x P r hr
  exact ⟨s, hs⟩

/-- Native smoothness of represented test fibers is stable under 2-base change. -/
theorem representablySmooth_baseChange {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : RepresentablySmooth f) :
    RepresentablySmooth (twoFiberProjection₂ f g) :=
  schemeMorphProperty_baseChange f g _ h

/-- Point-surjectivity of represented test fibers is stable under 2-base change. -/
theorem representablySurjective_baseChange {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H) (h : RepresentablySurjective f) :
    RepresentablySurjective (twoFiberProjection₂ f g) :=
  schemeMorphProperty_baseChange f g _ h

/-- Essential surjectivity locally for the fppf topology. A point-indexed
subcover permits the same scheme universe without a finite-cover restriction. -/
def LocallyEssentiallySurjective {F G : SchemePF.{u}} (f : F.StrongTrans G) : Prop :=
  ∀ (T : Scheme.{u}) (y : Fiber G T), ∃ cover : SchemeDescent.FppfCover.{u,u} T,
    ∀ i, ∃ x : Fiber F (cover.X i),
      Nonempty ((f.app (.mk (op (cover.X i)))).toFunctor.obj x ≅
        (G.map (cover.f i).op.toLoc).toFunctor.obj y)

/-- A smooth surjective represented test fiber itself supplies the required fppf local lift. -/
private theorem locallyEssentiallySurjective_of_smooth_surjective {F G : SchemePF.{u}}
    (f : F.StrongTrans G) (smooth : RepresentablySmooth f)
    (surjective : RepresentablySurjective f) : LocallyEssentiallySurjective f := by
  intro T y
  obtain ⟨r, hr⟩ := smooth T y
  obtain ⟨s, hs⟩ := surjective T y
  haveI : Smooth r.projection := hr
  haveI : Surjective s.projection := hs
  haveI : Surjective r.projection := by
    let e := r.iso s
    haveI : IsIso e.hom.left :=
      inferInstanceAs (IsIso ((Over.forget T).map e.hom))
    have hw : e.hom.left ≫ s.projection = r.projection := Over.w e.hom
    rw [← hw]
    infer_instance
  let cover : SchemeDescent.FppfCover.{u,u} T :=
    Precoverage.ZeroHypercover.singleton r.projection
      ((Scheme.singleton_mem_precoverage_iff SchemeDescent.FppfComponent r.projection).2
        ⟨r.projection.surjective, ⟨inferInstance, inferInstance⟩⟩)
  refine ⟨cover, fun i => ?_⟩
  let z := (r.equivalence.hom.app (.mk (op r.total))).toFunctor.obj ⟨⟨𝟙 r.total⟩⟩
  have hp : z.obj.right.down.as = r.projection := by
    have h := Discrete.eq_of_hom
      ((r.over.hom.as.app (.mk (op r.total))).toNatTrans.app ⟨⟨𝟙 r.total⟩⟩)
    simpa [z, twoFiberProjection₂, representedSchemeMap, liftedDiscrete] using h
  refine ⟨z.obj.left, ?_⟩
  haveI : IsIso z.obj.hom := z.property
  have he : ((schemePoint G y).app (.mk (op r.total))).toFunctor.obj z.obj.right =
      (G.map r.projection.op.toLoc).toFunctor.obj y := by
    change (G.map z.obj.right.down.as.op.toLoc).toFunctor.obj y = _
    rw [hp]
  exact ⟨asIso z.obj.hom ≪≫ eqToIso he⟩

/-- An étale equivalence relation presents an fppf sheaf as its quotient.
The kernel-pair condition uses the actual relation maps, and local
surjectivity expresses the sheaf quotient rather than a pointwise quotient. -/
structure EtaleRelationPresentation (H : Sheaf SchemeDescent.fppfTopology (Type u)) where
  chart : Scheme.{u}
  relation : Scheme.{u}
  source : relation ⟶ chart
  target : relation ⟶ chart
  source_etale : Etale source
  target_etale : Etale target
  quotient : yoneda.obj chart ⟶ H.val
  kernelPair (T : Scheme.{u}) (a b : T ⟶ chart) :
    quotient.app (op T) a = quotient.app (op T) b ↔
      ∃! r : T ⟶ relation, r ≫ source = a ∧ r ≫ target = b
  locallySurjective : Presheaf.IsLocallySurjective SchemeDescent.fppfTopology quotient

/-- The algebraic spaces of 6.4 are fppf sheaves presented by an étale
scheme equivalence relation. Smoothness is not included in their data. -/
structure AlgebraicSpace where
  sheaf : Sheaf SchemeDescent.fppfTopology (Type u)
  presentation : Nonempty (EtaleRelationPresentation sheaf)

/-- The groupoid pseudofunctor of an algebraic space is its discrete
sheaf of points on the same all-scheme base as realization groupoids. -/
def AlgebraicSpace.pseudofunctor (A : AlgebraicSpace.{u}) : SchemePF.{u} :=
  (A.sheaf.val ⋙ liftedDiscrete).toPseudoFunctor'

/-- A scheme's fppf sheaf has the identity étale equivalence-relation presentation. -/
private def representedEtalePresentation (X : Scheme.{u}) :
    EtaleRelationPresentation (SchemeDescent.fppfTopology.yoneda.obj X) where
  chart := X
  relation := X
  source := 𝟙 X
  target := 𝟙 X
  source_etale := inferInstance
  target_etale := inferInstance
  quotient := 𝟙 _
  kernelPair T a b := by
    change a = b ↔ ∃! r : T ⟶ X, r ≫ 𝟙 X = a ∧ r ≫ 𝟙 X = b
    simp only [Category.comp_id]
    constructor
    · intro hab
      subst b
      exact ⟨a, ⟨rfl, rfl⟩, fun r hr => hr.1⟩
    · rintro ⟨r, ⟨ha, hb⟩, _⟩
      exact ha.symm.trans hb
  locallySurjective := inferInstance

/-- Native fppf subcanonicity embeds every scheme into the defined algebraic spaces. -/
private def representedAlgebraicSpace (X : Scheme.{u}) : AlgebraicSpace.{u} where
  sheaf := SchemeDescent.fppfTopology.yoneda.obj X
  presentation := ⟨representedEtalePresentation X⟩

/-- A groupoid pseudofunctor is an algebraic space when it is naturally
equivalent to the discrete sheaf of an étale equivalence-relation quotient. -/
def IsAlgebraicSpace (F : SchemePF.{u}) : Prop :=
  ∃ A : AlgebraicSpace.{u}, Nonempty (Bicategory.Equivalence A.pseudofunctor F)

/-- The discrete pseudofunctor of an algebraic space is an fppf stack,
by its actual sheaf condition. -/
theorem AlgebraicSpace.isStack (A : AlgebraicSpace.{u}) :
    A.pseudofunctor.IsStack SchemeDescent.fppfTopology := by
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  rw [Pseudofunctor.isStackFor_iff]
  have hs := ((isSheaf_iff_isSheaf_of_type SchemeDescent.fppfTopology A.sheaf.val).1
    A.sheaf.cond) R hR
  let f (i : R.arrows.category) := i.obj.hom
  let comparison := A.pseudofunctor.toDescentData f
  have ff : comparison.FullyFaithful :=
    { preimage := fun {M N} p => eqToHom (ULift.ext _ _ (Discrete.ext
        (hs.isSeparatedFor.ext (fun {Y} {h} hh =>
          Discrete.eq_of_hom (p.hom (Presieve.categoryMk R.arrows h hh))))))
      map_preimage := by
        intro M N p
        apply Pseudofunctor.DescentData.hom_ext
        intro i
        exact liftedDiscrete_hom_ext _ _
      preimage_map := by
        intro M N p
        exact liftedDiscrete_hom_ext _ _ }
  haveI : comparison.Full := ff.full
  haveI : comparison.Faithful := ff.faithful
  haveI : comparison.EssSurj := ⟨fun D => by
    let family : Presieve.FamilyOfElements A.sheaf.val R.arrows :=
      fun _ h hh => (D.obj (Presieve.categoryMk R.arrows h hh)).down.as
    have compatible : family.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ h₁ h₂ hh₁ hh₂ w
      exact Discrete.eq_of_hom (D.hom (g₁ ≫ h₁)
        (i₁ := Presieve.categoryMk R.arrows h₁ hh₁)
        (i₂ := Presieve.categoryMk R.arrows h₂ hh₂) g₁ g₂ rfl w.symm)
    let z := hs.amalgamate family compatible
    refine ⟨⟨⟨z⟩⟩, ⟨Pseudofunctor.DescentData.isoMk (fun i => ?_) ?_⟩⟩
    · apply eqToIso
      apply ULift.ext
      apply Discrete.ext
      exact hs.isAmalgamation compatible i.obj.hom i.property
    · intros
      exact liftedDiscrete_hom_ext _ _⟩
  change comparison.IsEquivalence
  exact {}

/-- The actual map of the scheme chart into the presented algebraic space. -/
def EtaleRelationPresentation.chartMap {A : AlgebraicSpace.{u}}
    (r : EtaleRelationPresentation A.sheaf) :
    (representedScheme r.chart).StrongTrans A.pseudofunctor where
  app a := liftedDiscrete.map (r.quotient.app a.as)
  naturality {a b} g := eqToIso (by
    change liftedDiscrete.map ((yoneda.obj r.chart).map g.as) ≫
        liftedDiscrete.map (r.quotient.app b.as) =
      liftedDiscrete.map (r.quotient.app a.as) ≫
        liftedDiscrete.map (A.sheaf.val.map g.as)
    rw [← liftedDiscrete.map_comp, ← liftedDiscrete.map_comp, r.quotient.naturality])
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact liftedDiscrete_hom_ext _ _
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact liftedDiscrete_hom_ext _ _
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    exact liftedDiscrete_hom_ext _ _

/-- Representation of a test 2-fiber by an algebraic space, with its
projection retained. This generality is required in the definition of
an algebraic stack; scheme-representability is proved separately for Real. -/
structure SpaceRepresentationOver {T : Scheme.{u}} (H : SchemePF.{u})
    (q : H.StrongTrans (representedScheme T)) where
  total : AlgebraicSpace.{u}
  projection : total.pseudofunctor.StrongTrans (representedScheme T)
  equivalence : Bicategory.Equivalence total.pseudofunctor H
  over : equivalence.hom ≫ q ≅ projection

/-- The scheme-to-space embedding transports the actual representation and its projection. -/
private def spaceRepresentationOfSchemeRepresentation {T : Scheme.{u}} {H : SchemePF.{u}}
    {q : H.StrongTrans (representedScheme T)} (r : SchemeRepresentationOver H q) :
    SpaceRepresentationOver H q where
  total := representedAlgebraicSpace r.total
  projection := representedSchemeMap r.projection
  equivalence := r.equivalence
  over := r.over

/-- An algebraic-space morphism to a scheme is smooth if its étale scheme
chart has a native smooth composite to that scheme. -/
def AlgebraicSpace.SmoothOver (A : AlgebraicSpace.{u}) {T : Scheme.{u}}
    (p : A.pseudofunctor.StrongTrans (representedScheme T)) : Prop :=
  ∃ (r : EtaleRelationPresentation A.sheaf) (f : r.chart ⟶ T),
    Nonempty (TransIso (Pseudofunctor.StrongTrans.vcomp (r.chartMap (A := A)) p) (representedSchemeMap f)) ∧ Smooth f

/-- The identity étale chart carries native scheme smoothness into space smoothness. -/
private theorem representedAlgebraicSpace_smoothOver {X T : Scheme.{u}}
    (f : X ⟶ T) (hf : Smooth f) :
    (representedAlgebraicSpace X).SmoothOver (representedSchemeMap f) := by
  refine ⟨representedEtalePresentation X, f, ⟨?_⟩, hf⟩
  refine Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (liftedDiscreteNatIso (fun _ => Iso.refl _))) ?_
  intro a b k
  apply Cat.Hom₂.ext
  apply CategoryTheory.NatTrans.ext
  funext h
  exact liftedDiscrete_hom_ext _ _

/-- General representability by algebraic spaces, used for stack diagonals. -/
def RepresentableBySpaces {F G : SchemePF.{u}} (f : F.StrongTrans G) : Prop :=
  ∀ (T : Scheme.{u}) (x : Fiber G T), Nonempty (SpaceRepresentationOver
    (twoFiberProduct f (schemePoint G x)) (twoFiberProjection₂ f (schemePoint G x)))

/-- Smoothness on space-represented test fibers, for the general definition
of an algebraic stack in 6.4. -/
def SpaceRepresentablySmooth {F G : SchemePF.{u}} (f : F.StrongTrans G) : Prop :=
  ∀ (T : Scheme.{u}) (x : Fiber G T),
    ∃ r : SpaceRepresentationOver (twoFiberProduct f (schemePoint G x))
      (twoFiberProjection₂ f (schemePoint G x)), r.total.SmoothOver r.projection

/-- The general algebraic stack definition of 6.4: groupoid fibers, fppf
stack condition, algebraic-space diagonal, and a smooth surjective atlas.
No scheme-diagonal restriction is built into this definition. -/
def IsAlgebraicStack (F : SchemePF.{u}) : Prop :=
  (∀ T, IsGroupoid (Fiber F T)) ∧ F.IsStack SchemeDescent.fppfTopology ∧
  RepresentableBySpaces (diagonal F) ∧
  ∃ (U : Scheme.{u}) (atlas : (representedScheme U).StrongTrans F),
    SpaceRepresentablySmooth atlas ∧ LocallyEssentiallySurjective atlas

/-- Stronger scheme-represented smooth atlases imply the general
algebraic-stack condition once the actual diagonal is scheme represented. -/
theorem isAlgebraicStack_of_schemeAtlas (F : SchemePF.{u})
    [∀ T, IsGroupoid (Fiber F T)] [F.IsStack SchemeDescent.fppfTopology]
    (diag : RepresentableBySchemes (diagonal F)) (U : Scheme.{u})
    (atlas : (representedScheme U).StrongTrans F)
    (smooth : RepresentablySmooth atlas) (surjective : RepresentablySurjective atlas) :
    IsAlgebraicStack F := by
  refine ⟨(fun T => inferInstance), inferInstance, ?_, U, atlas, ?_,
    locallyEssentiallySurjective_of_smooth_surjective atlas smooth surjective⟩
  · intro T x
    obtain ⟨r⟩ := diag T x
    exact ⟨spaceRepresentationOfSchemeRepresentation r⟩
  · intro T x
    obtain ⟨r, hr⟩ := smooth T x
    exact ⟨spaceRepresentationOfSchemeRepresentation r,
      representedAlgebraicSpace_smoothOver r.projection hr⟩

end

end SHIGURE.StackGeometry

namespace SHIGURE.StackGeometry

noncomputable section

/-- The native fppf sheaf of a scheme, with its identity étale presentation. -/
def representedSchemeAlgebraicSpace (X : AlgebraicGeometry.Scheme.{u}) : AlgebraicSpace.{u} :=
  representedAlgebraicSpace X

/-- Every represented scheme is an fppf stack on the original all-scheme base. -/
theorem representedScheme_isStack (X : AlgebraicGeometry.Scheme.{u}) :
    (representedScheme X).IsStack SchemeDescent.fppfTopology :=
  (representedSchemeAlgebraicSpace X).isStack

end
end SHIGURE.StackGeometry
