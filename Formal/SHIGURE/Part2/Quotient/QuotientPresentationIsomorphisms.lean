import Formal.SHIGURE.Part2.Quotient.QuotientPullbackFunctor
import Formal.SHIGURE.Part2.Schemes.PseudofunctorEquivalenceOfFibers

/-! # Isomorphic presentations of actual torsor quotients

Equivariant isomorphisms of the acted-on schemes preserve the original
torsors and their arrows. Native group isomorphisms transport their actions.
The pullback comparisons retain the actual total-space projections.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section
universe u

variable {S : Scheme.{u}} {G : Grp (Over S)} {X Y : Over S}
variable {a : RightSchemeAction G X} {b : RightSchemeAction G Y}

/-- Postcomposition by an actual equivariant scheme isomorphism retains
the original torsor, base map, and coefficient action. -/
def quotientTargetChangeObject (e : EquivariantIso a b) {T : Scheme.{u}}
    (Q : QuotientObject a T) : QuotientObject b T where
  base := Q.base
  torsor := Q.torsor
  map := Q.map ≫ e.iso.hom
  equivariant := by
    rw [← Category.id_comp (𝟙 G.X), ← tensorHom_comp_tensorHom,
      Category.assoc, e.equivariant, ← Category.assoc, Q.equivariant,
      Category.assoc]

/-- Every original equivariant torsor arrow is retained without replacing
it by a representative of its isomorphism class. -/
def quotientTargetChangeHom (e : EquivariantIso a b) {T : Scheme.{u}}
    {P Q : QuotientObject a T} (f : P ⟶ Q) :
    quotientTargetChangeObject e P ⟶ quotientTargetChangeObject e Q where
  base_eq := f.base_eq
  iso := f.iso
  overTest := f.overTest
  preservesMap := by
    change f.iso.iso.hom ≫ (Q.map ≫ e.iso.hom) = P.map ≫ e.iso.hom
    rw [← Category.assoc, f.preservesMap]

/-- The actual functor on quotient fibers changes only the equivariant
coefficient map, by postcomposition with the selected scheme isomorphism. -/
def quotientTargetChange (e : EquivariantIso a b) (T : Scheme.{u}) :
    QuotientObject a T ⥤ QuotientObject b T where
  obj := quotientTargetChangeObject e
  map := quotientTargetChangeHom e
  map_id _ := by apply QuotientObject.Hom.ext; rfl
  map_comp _ _ := by apply QuotientObject.Hom.ext; rfl

/-- Target transport retains the original torsor isomorphism and therefore reflects equality of arrows. -/
instance quotientTargetChange_faithful (e : EquivariantIso a b) (T : Scheme.{u}) :
    (quotientTargetChange e T).Faithful where
  map_injective h := QuotientObject.Hom.ext _ _ (congrArg (fun f => f.iso.iso) h)

/-- Every transported arrow recovers an original arrow by cancelling the target isomorphism. -/
instance quotientTargetChange_full (e : EquivariantIso a b) (T : Scheme.{u}) :
    (quotientTargetChange e T).Full where
  map_surjective {P Q} f := by
    let g : P ⟶ Q := {
      base_eq := f.base_eq
      iso := f.iso
      overTest := f.overTest
      preservesMap := by
        apply (cancel_mono e.iso.hom).mp
        simpa only [Category.assoc] using f.preservesMap }
    exact ⟨g, QuotientObject.Hom.ext _ _ rfl⟩

/-- The inverse acted-on scheme isomorphism produces an actual preimage
with the same torsor, rather than supplying an equivalence as input data. -/
instance quotientTargetChange_essSurj (e : EquivariantIso a b) (T : Scheme.{u}) :
    (quotientTargetChange e T).EssSurj where
  mem_essImage Q := by
    let P := quotientTargetChangeObject e.symm Q
    let h : (quotientTargetChange e T).obj P ⟶ Q := {
      base_eq := rfl
      iso := EquivariantIso.refl _
      overTest := by change 𝟙 _ ≫ Q.torsor.total.hom = _; exact Category.id_comp _
      preservesMap := by
        change 𝟙 _ ≫ Q.map = (Q.map ≫ e.iso.inv) ≫ e.iso.hom
        simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
    exact ⟨P, ⟨asIso h⟩⟩

/-- The ordinary fiber equivalence is obtained from the actual functor
and the retained arrows, with the reverse scheme isomorphism supplying preimages. -/
def quotientTargetChangeEquivalence (e : EquivariantIso a b) (T : Scheme.{u}) :
    QuotientObject a T ≌ QuotientObject b T := by
  letI : (quotientTargetChange e T).IsEquivalence := {}
  exact (quotientTargetChange e T).asEquivalence

/-- Target postcomposition commutes with actual torsor pullback; its
comparison is the identity of the original pullback torsor. -/
def quotientTargetChangePullbackIso (e : EquivariantIso a b) {T U : Scheme.{u}}
    (Q : QuotientObject a T) (f : U ⟶ T) :
    quotientTargetChangeObject e (Q.baseChange f) ≅
      (quotientTargetChangeObject e Q).baseChange f := by
  let h : quotientTargetChangeObject e (Q.baseChange f) ⟶
      (quotientTargetChangeObject e Q).baseChange f := {
    base_eq := rfl
    iso := EquivariantIso.refl _
    overTest := by change 𝟙 _ ≫ _ = _; exact Category.id_comp _
    preservesMap := by
      change 𝟙 _ ≫ (Q.torsor.baseChangeProjection f ≫ (Q.map ≫ e.iso.hom)) =
        (Q.torsor.baseChangeProjection f ≫ Q.map) ≫ e.iso.hom
      simp only [Category.id_comp, Category.assoc] }
  exact asIso h

/-- The retained torsor comparison is natural on every quotient arrow. -/
def quotientTargetChangeNaturality (e : EquivariantIso a b) {T U : Scheme.{u}}
    (f : U ⟶ T) :
    quotientPullback a f ⋙ quotientTargetChange e U ≅
      quotientTargetChange e T ⋙ quotientPullback b f :=
  NatIso.ofComponents (fun Q => quotientTargetChangePullbackIso e Q f) (by
    intro P Q h
    apply QuotientObject.Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change (h.baseChange f).iso.iso.hom.left ≫ 𝟙 _ =
      𝟙 _ ≫ ((quotientTargetChangeHom e h).baseChange f).iso.iso.hom.left
    simp only [Category.comp_id, Category.id_comp]
    apply pullback.hom_ext (f := Q.torsor.total.hom) (g := f)
    · exact (h.baseChange_fst f).trans ((quotientTargetChangeHom e h).baseChange_fst f).symm
    · exact (h.baseChange f).overTest.trans
        ((quotientTargetChangeHom e h).baseChange f).overTest.symm)

/-- Pulling back the retained identity torsor comparison is again the
identity on its native pullback total scheme. -/
private theorem quotientTargetChangePullbackIso_baseChange (e : EquivariantIso a b)
    {T U V : Scheme.{u}} (Q : QuotientObject a T) (f : U ⟶ T) (g : V ⟶ U) :
    ((quotientTargetChangePullbackIso e Q f).hom.baseChange g).iso.iso.hom.left = 𝟙 _ := by
  let h := (quotientTargetChangePullbackIso e Q f).hom
  let m : pullback (pullback.snd Q.torsor.total.hom f) g ⟶
      pullback (pullback.snd Q.torsor.total.hom f) g :=
    (h.baseChange g).iso.iso.hom.left
  change m = 𝟙 _
  apply pullback.hom_ext
  · have hf := h.baseChange_fst g
    change m ≫ pullback.fst (pullback.snd Q.torsor.total.hom f) g =
      pullback.fst (pullback.snd Q.torsor.total.hom f) g ≫ 𝟙 _ at hf
    simpa only [Category.comp_id, Category.id_comp] using hf
  · have hs := (h.baseChange g).overTest
    change m ≫ pullback.snd (pullback.snd Q.torsor.total.hom f) g =
      pullback.snd (pullback.snd Q.torsor.total.hom f) g at hs
    simpa only [Category.id_comp] using hs

/-- The target-transport component, viewed in the native category of categories. -/
private abbrev quotientTargetChangeApp (e : EquivariantIso a b)
    (c : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (quotientPseudofunctor a).obj c ⟶ (quotientPseudofunctor b).obj c :=
  (quotientTargetChange e c.as.unop).toCatHom

/-- The category-level naturality isomorphism for target transport along an arbitrary test map. -/
private abbrev quotientTargetChangeNatCat (e : EquivariantIso a b)
    {c d : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : c ⟶ d) :
    (quotientPseudofunctor a).map f ≫ quotientTargetChangeApp e d ≅
      quotientTargetChangeApp e c ≫ (quotientPseudofunctor b).map f :=
  Cat.Hom.isoMk (quotientTargetChangeNaturality e f.as.unop)

/-- The pullback unit comparison is the same native torsor projection
before and after changing the equivariant coefficient map. -/
private theorem quotientTargetChangeNatCat_id (e : EquivariantIso a b)
    (c : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (quotientTargetChangeNatCat e (𝟙 c)).hom ≫
        Bicategory.whiskerLeft (quotientTargetChangeApp e c)
          ((quotientPseudofunctor b).mapId c).hom =
      Bicategory.whiskerRight ((quotientPseudofunctor a).mapId c).hom
          (quotientTargetChangeApp e c) ≫
        (Bicategory.leftUnitor (quotientTargetChangeApp e c)).hom ≫
        (Bicategory.rightUnitor (quotientTargetChangeApp e c)).inv := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext Q
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans,
    CategoryTheory.Functor.leftUnitor_hom_app, CategoryTheory.Functor.rightUnitor_inv_app]
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  change (𝟙 _) ≫ pullback.fst Q.torsor.total.hom (𝟙 _) =
    pullback.fst Q.torsor.total.hom (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Read the original composition constraint before applying any target change. -/
private theorem quotientPF_mapComp_left {c d z : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : c ⟶ d) (g : d ⟶ z) (Q : QuotientObject a c.as.unop) :
    (((quotientPseudofunctor a).mapComp f g).hom.toNatTrans.app Q).iso.iso.hom.left =
      ((Over.pullbackComp g.as.unop f.as.unop).hom.app Q.torsor.total).left := by
  change (inv (quotientPullbackCompComponent Q f.as.unop g.as.unop)).iso.iso.hom.left = _
  rw [quotientHom_inv_total]
  rfl

/-- The pullback composition comparison has the same native total map;
the new comparisons are identities of the retained torsors. -/
private theorem quotientTargetChangeNatCat_comp (e : EquivariantIso a b)
    {c d z : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : c ⟶ d) (g : d ⟶ z) :
    (quotientTargetChangeNatCat e (f ≫ g)).hom ≫
        Bicategory.whiskerLeft (quotientTargetChangeApp e c)
          ((quotientPseudofunctor b).mapComp f g).hom =
      Bicategory.whiskerRight ((quotientPseudofunctor a).mapComp f g).hom
          (quotientTargetChangeApp e z) ≫
        (Bicategory.associator ((quotientPseudofunctor a).map f)
          ((quotientPseudofunctor a).map g) (quotientTargetChangeApp e z)).hom ≫
        Bicategory.whiskerLeft ((quotientPseudofunctor a).map f)
          (quotientTargetChangeNatCat e g).hom ≫
        (Bicategory.associator ((quotientPseudofunctor a).map f)
          (quotientTargetChangeApp e d) ((quotientPseudofunctor b).map g)).inv ≫
        Bicategory.whiskerRight (quotientTargetChangeNatCat e f).hom
          ((quotientPseudofunctor b).map g) ≫
        (Bicategory.associator (quotientTargetChangeApp e c)
          ((quotientPseudofunctor b).map f) ((quotientPseudofunctor b).map g)).hom := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext Q
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
    CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app]
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  change (𝟙 _) ≫
      (((quotientPseudofunctor b).mapComp f g).hom.toNatTrans.app
        (quotientTargetChangeObject e Q)).iso.iso.hom.left =
    (((quotientPseudofunctor a).mapComp f g).hom.toNatTrans.app Q).iso.iso.hom.left ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((quotientTargetChangePullbackIso e Q f.as.unop).hom.baseChange g.as.unop).iso.iso.hom.left ≫
      𝟙 _
  rw [quotientPF_mapComp_left, quotientPF_mapComp_left,
    quotientTargetChangePullbackIso_baseChange]
  simp only [Category.id_comp, Category.comp_id]
  exact (Category.comp_id _).symm

/-- An equivariant target isomorphism induces the actual natural
transformation on torsor quotients, including native pullback coherence. -/
def quotientTargetChangeTransformation (e : EquivariantIso a b) :
    (quotientPseudofunctor a).StrongTrans (quotientPseudofunctor b) where
  app c := quotientTargetChangeApp e c
  naturality f := quotientTargetChangeNatCat e f
  naturality_naturality cell := by
    obtain rfl := obj_ext_of_isDiscrete cell
    rw [show cell = 𝟙 _ from Subsingleton.elim _ _]
    simp
  naturality_id c := quotientTargetChangeNatCat_id e c
  naturality_comp f g := quotientTargetChangeNatCat_comp e f g

/-- Isomorphic acted-on schemes have naturally equivalent actual torsor
quotients. The component functor still retains every original torsor arrow. -/
def quotientTargetChangePseudofunctorEquivalence (e : EquivariantIso a b) :
    Bicategory.Equivalence (quotientPseudofunctor a) (quotientPseudofunctor b) :=
  SchemeDescent.PseudofunctorEquivalenceOfFibers.equivalence
    (quotientTargetChangeTransformation e)
    (fun c => quotientTargetChangeEquivalence e c.as.unop) (fun _ => Iso.refl _)

section GroupChange

variable {H : Grp (Over S)}

/-- The same fppf trivializing cover transports along a native group
isomorphism. The total scheme and its structural projection are retained. -/
def RightTorsor.changeGroup (e : H ≅ G) {T : Over S} (P : RightTorsor G T) :
    RightTorsor H T where
  total := P.total
  action := P.action.restrict ((Over.pullback T.hom).mapGrp.map e.hom)
  locallyTrivial := by
    obtain ⟨cover, ht⟩ := P.locallyTrivial
    let eb := (Over.pullback T.hom).mapGrp.mapIso e
    refine ⟨cover, fun i => ?_⟩
    obtain ⟨l⟩ := ht i
    let ebi := (Over.pullback (cover.f i)).mapGrp.mapIso eb
    exact ⟨((P.action.baseChangeRestrict eb.hom (cover.f i)).trans
      (l.restrict ebi.hom)).trans (regularActionIso ebi).symm⟩

/-- Base-changed group points commute with the actual pullback of a
native group homomorphism. -/
theorem groupBaseChangePoints_mapGroup (h : H ⟶ G) {T : Scheme.{u}} (f : T ⟶ S)
    (U : Over T) (g : U ⟶ (groupBaseChange H f).X) :
    groupBaseChangePoints G f U (g ≫ ((Over.pullback f).mapGrp.map h).hom.hom) =
      groupBaseChangePoints H f U g ≫ h.hom.hom := by
  apply Over.OverMorphism.ext
  change (g.left ≫ ((Over.pullback f).map h.hom.hom).left) ≫
      pullback.fst G.X.hom f = (g.left ≫ pullback.fst H.X.hom f) ≫ h.hom.hom.left
  rw [Over.pullback_map_left, Category.assoc, pullback.lift_fst, Category.assoc]

/-- On every native test over the torsor base, the transported action is
the original action evaluated at the selected group isomorphism. -/
theorem RightTorsor.changeGroup_points (e : H ≅ G) {T : Over S} (P : RightTorsor G T)
    (U : Over T.left) (x : U ⟶ P.total)
    (g : U ⟶ (groupBaseChange H T.hom).X) :
    CartesianMonoidalCategory.lift ((Over.map T.hom).map x)
        (groupBaseChangePoints H T.hom U g) ≫ (P.changeGroup e).actionOverBase.action =
      CartesianMonoidalCategory.lift ((Over.map T.hom).map x)
        (groupBaseChangePoints H T.hom U g ≫ e.hom.hom.hom) ≫ P.actionOverBase.action := by
  let eb := (Over.pullback T.hom).mapGrp.mapIso e
  calc
    _ = (Over.map T.hom).map
        (CartesianMonoidalCategory.lift x g ≫ (P.changeGroup e).action.action) :=
      (P.changeGroup e).actionOverBase_points U x g
    _ = (Over.map T.hom).map
        (CartesianMonoidalCategory.lift x (g ≫ eb.hom.hom.hom) ≫ P.action.action) := by
      apply congrArg ((Over.map T.hom).map)
      change CartesianMonoidalCategory.lift x g ≫
          (𝟙 P.total ⊗ₘ eb.hom.hom.hom) ≫ P.action.action = _
      rw [CartesianMonoidalCategory.lift_map_assoc, Category.comp_id]
    _ = CartesianMonoidalCategory.lift ((Over.map T.hom).map x)
        (groupBaseChangePoints G T.hom U (g ≫ eb.hom.hom.hom)) ≫
          P.actionOverBase.action := (P.actionOverBase_points U x _).symm
    _ = _ := by
      have hg := groupBaseChangePoints_mapGroup e.hom T.hom U g
      exact congrArg (fun z => CartesianMonoidalCategory.lift ((Over.map T.hom).map x) z ≫
        P.actionOverBase.action) hg

/-- Restriction to the original coefficient base commutes with changing
the native acting group, as an equality of actual action morphisms. -/
theorem RightTorsor.changeGroup_actionOverBase (e : H ≅ G) {T : Over S}
    (P : RightTorsor G T) :
    (P.changeGroup e).actionOverBase.action =
      (𝟙 P.totalOverBase ⊗ₘ e.hom.hom.hom) ≫ P.actionOverBase.action := by
  let D := P.totalOverBase ⊗ H.X
  let x : D ⟶ P.totalOverBase := CartesianMonoidalCategory.fst _ _
  let g : D ⟶ H.X := CartesianMonoidalCategory.snd _ _
  let V : Over T.left := Over.mk (x.left ≫ P.total.hom)
  let xv : V ⟶ P.total := Over.homMk x.left rfl
  let gs : (Over.map T.hom).obj V ⟶ H.X := Over.homMk g.left (by
    change g.left ≫ H.X.hom = (x.left ≫ P.total.hom) ≫ T.hom
    exact g.w.trans (by
      simpa only [RightTorsor.totalOverBase, Over.mk_hom, Category.assoc] using x.w.symm))
  let gv := (groupBaseChangePoints H T.hom V).symm gs
  have hn := P.changeGroup_points e V xv gv
  have hg : groupBaseChangePoints H T.hom V gv = gs :=
    (groupBaseChangePoints H T.hom V).apply_symm_apply gs
  rw [hg] at hn
  have hs := congrArg (fun z => z.left) hn
  simp only [Over.comp_left] at hs
  have hu : (CartesianMonoidalCategory.lift ((Over.map T.hom).map xv) gs).left =
      𝟙 D.left := by
    change pullback.lift x.left g.left (x.w.trans g.w.symm) = 𝟙 D.left
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.id_comp]; rfl
    · simp only [pullback.lift_snd, Category.id_comp]; rfl
  have ew : e.hom.hom.hom.left ≫ G.X.hom = H.X.hom := by
    simpa only [Functor.id_map] using e.hom.hom.hom.w
  have hm : (CartesianMonoidalCategory.lift ((Over.map T.hom).map xv)
      (gs ≫ e.hom.hom.hom)).left =
      (𝟙 P.totalOverBase ⊗ₘ e.hom.hom.hom).left := by
    change pullback.lift x.left (g.left ≫ e.hom.hom.hom.left)
      (by rw [Category.assoc, ew]; exact x.w.trans g.w.symm) = _
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have h := congrArg (fun z => z.left)
        (CartesianMonoidalCategory.tensorHom_fst (𝟙 P.totalOverBase) e.hom.hom.hom)
      simpa only [Over.comp_left, Over.id_left, Category.comp_id] using h.symm
    · rw [pullback.lift_snd]
      have h := congrArg (fun z => z.left)
        (CartesianMonoidalCategory.tensorHom_snd (𝟙 P.totalOverBase) e.hom.hom.hom)
      exact h.symm
  rw [hu, hm] at hs
  apply Over.OverMorphism.ext
  exact (Category.id_comp _).symm.trans hs

/-- Change the native acting group of an actual quotient object; the
coefficient map and the total scheme remain the original ones. -/
def quotientGroupChangeObject (e : H ≅ G) {T : Scheme.{u}}
    (Q : QuotientObject a T) : QuotientObject (a.restrict e.hom) T where
  base := Q.base
  torsor := Q.torsor.changeGroup e
  map := Q.map
  equivariant := by
    change (Q.map ⊗ₘ 𝟙 H.X) ≫ (𝟙 X ⊗ₘ e.hom.hom.hom) ≫ a.action =
      (Q.torsor.changeGroup e).actionOverBase.action ≫ Q.map
    rw [RightTorsor.changeGroup_actionOverBase]
    have h := congrArg (fun z => (𝟙 Q.torsor.totalOverBase ⊗ₘ e.hom.hom.hom) ≫ z)
      Q.equivariant
    simpa only [← Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id] using h

/-- Actual quotient arrows transport by the same group isomorphism on
their source and target actions. Their scheme isomorphisms are retained. -/
def quotientGroupChangeHom (e : H ≅ G) {T : Scheme.{u}}
    {P Q : QuotientObject a T} (f : P ⟶ Q) :
    quotientGroupChangeObject e P ⟶ quotientGroupChangeObject e Q where
  base_eq := f.base_eq
  iso := {
    iso := f.iso.iso
    equivariant := by
      change (f.iso.iso.hom ⊗ₘ 𝟙 H.X) ≫
          (Q.torsor.changeGroup e).actionOverBase.action =
        (P.torsor.changeGroup e).actionOverBase.action ≫ f.iso.iso.hom
      rw [RightTorsor.changeGroup_actionOverBase, RightTorsor.changeGroup_actionOverBase]
      exact (f.iso.restrict e.hom).equivariant }
  overTest := f.overTest
  preservesMap := f.preservesMap

/-- The original quotient torsor groupoid is transported along a native
group isomorphism, on objects and every isomorphism. -/
def quotientGroupChange (e : H ≅ G) (T : Scheme.{u}) :
    QuotientObject a T ⥤ QuotientObject (a.restrict e.hom) T where
  obj := quotientGroupChangeObject e
  map := quotientGroupChangeHom e
  map_id _ := by apply QuotientObject.Hom.ext; rfl
  map_comp _ _ := by apply QuotientObject.Hom.ext; rfl

/-- Group transport retains the original torsor isomorphism and therefore reflects equality of arrows. -/
instance quotientGroupChange_faithful (e : H ≅ G) (T : Scheme.{u}) :
    (quotientGroupChange (a := a) e T).Faithful where
  map_injective h := QuotientObject.Hom.ext _ _ (congrArg (fun f => f.iso.iso) h)

/-- Equivariance for the transported group reflects original equivariance,
by cancellation of the genuine group isomorphism. -/
instance quotientGroupChange_full (e : H ≅ G) (T : Scheme.{u}) :
    (quotientGroupChange (a := a) e T).Full where
  map_surjective {P Q} f := by
    let h : P ⟶ Q := {
      base_eq := f.base_eq
      iso := {
        iso := f.iso.iso
        equivariant := by
          have hf := f.iso.equivariant
          change (f.iso.iso.hom ⊗ₘ 𝟙 H.X) ≫
              (Q.torsor.changeGroup e).actionOverBase.action =
            (P.torsor.changeGroup e).actionOverBase.action ≫ f.iso.iso.hom at hf
          rw [RightTorsor.changeGroup_actionOverBase,
            RightTorsor.changeGroup_actionOverBase] at hf
          apply (cancel_epi (𝟙 P.torsor.totalOverBase ⊗ₘ e.hom.hom.hom)).mp
          simpa only [← Category.assoc, tensorHom_comp_tensorHom,
            Category.id_comp, Category.comp_id] using hf }
      overTest := f.overTest
      preservesMap := f.preservesMap }
    exact ⟨h, QuotientObject.Hom.ext _ _ rfl⟩

/-- Restricting an action along a group isomorphism and its inverse
recovers the original action on its original acted-on scheme. -/
def RightSchemeAction.restrictIsoInverse (a : RightSchemeAction G X) (e : H ≅ G) :
    EquivariantIso ((a.restrict e.hom).restrict e.inv) a := by
  let c := a.restrictComp e.hom e.inv
  rw [e.inv_hom_id] at c
  refine c.trans { iso := Iso.refl X, equivariant := ?_ }
  simp [RightSchemeAction.restrict]

/-- Applying inverse native group changes recovers the original action. -/
private theorem RightTorsor.changeGroup_inverse_action (e : H ≅ G) {T : Over S}
    (P : RightTorsor H T) :
    ((P.changeGroup e.symm).changeGroup e).actionOverBase.action = P.actionOverBase.action := by
  rw [RightTorsor.changeGroup_actionOverBase, RightTorsor.changeGroup_actionOverBase]
  have he : e.hom.hom.hom ≫ e.symm.hom.hom.hom = 𝟙 H.X :=
    ((Grp.forget (Over S)).mapIso e).hom_inv_id
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, he]
  have hid : (𝟙 P.totalOverBase ⊗ₘ 𝟙 H.X) = 𝟙 (P.totalOverBase ⊗ H.X) :=
    id_tensorHom_id _ _
  exact (congrArg (fun z => z ≫ P.actionOverBase.action) hid).trans (Category.id_comp _)

/-- The inverse group isomorphism supplies an actual preimage object. -/
def quotientGroupChangeInverseObject (e : H ≅ G) {T : Scheme.{u}}
    (Q : QuotientObject (a.restrict e.hom) T) : QuotientObject a T where
  base := Q.base
  torsor := Q.torsor.changeGroup e.symm
  map := Q.map
  equivariant := by
    change (Q.map ⊗ₘ 𝟙 G.X) ≫ a.action =
      (Q.torsor.changeGroup e.symm).actionOverBase.action ≫ Q.map
    rw [RightTorsor.changeGroup_actionOverBase]
    apply (cancel_epi (𝟙 Q.torsor.totalOverBase ⊗ₘ e.hom.hom.hom)).mp
    have he : e.hom.hom.hom ≫ e.symm.hom.hom.hom = 𝟙 H.X :=
      ((Grp.forget (Over S)).mapIso e).hom_inv_id
    have h := Q.equivariant
    change (Q.map ⊗ₘ 𝟙 H.X) ≫ (𝟙 X ⊗ₘ e.hom.hom.hom) ≫ a.action =
      Q.torsor.actionOverBase.action ≫ Q.map at h
    simpa only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, he, id_tensorHom_id] using h

end GroupChange

end

end SHIGURE.StackGeometry
