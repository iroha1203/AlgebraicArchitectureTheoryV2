import Formal.SHIGURE.Part2.Quotient.QuotientPresentationIsomorphisms

/-! # Native group isomorphisms and torsor quotients

Changing a native acting group retains the original total schemes and
transports their fppf trivializations. The native pullback comparison is
forced by naturality of the monoidal slice pullback comparison.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section
universe u

variable {S : Scheme.{u}} {G H : Grp (Over S)} {X : Over S}
variable {a : RightSchemeAction G X}

/-- Iso formation is checked on abstract quotient objects before
specializing them to transported native action data. -/
private def quotientIsoOfNativeArrow {K : Grp (Over S)} {Z : Over S}
    {c : RightSchemeAction K Z} {T : Scheme.{u}}
    (A B : QuotientObject c T) (h : A ⟶ B) : A ≅ B := asIso h

/-- The inverse native group change recovers the original action. -/
private theorem inverseGroupChange_action (e : H ≅ G) {T : Over S}
    (P : RightTorsor H T) :
    ((P.changeGroup e.symm).changeGroup e).actionOverBase.action = P.actionOverBase.action := by
  rw [RightTorsor.changeGroup_actionOverBase, RightTorsor.changeGroup_actionOverBase]
  have he : e.hom.hom.hom ≫ e.symm.hom.hom.hom = 𝟙 H.X :=
    ((Grp.forget (Over S)).mapIso e).hom_inv_id
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, he]
  have hid : (𝟙 P.totalOverBase ⊗ₘ 𝟙 H.X) = 𝟙 (P.totalOverBase ⊗ H.X) :=
    id_tensorHom_id _ _
  exact (congrArg (fun z => z ≫ P.actionOverBase.action) hid).trans (Category.id_comp _)

/-- Reverse group transport gives an actual quotient object over the same
test scheme, with a retained identity total-space isomorphism back to it. -/
def quotientGroupChangeInverseIso (e : H ≅ G) {T : Scheme.{u}}
    (Q : QuotientObject (a.restrict e.hom) T) :
    quotientGroupChangeObject e (quotientGroupChangeInverseObject (a := a) e Q) ≅ Q := by
  let P : QuotientObject a T := quotientGroupChangeInverseObject (a := a) e Q
  let A : QuotientObject (a.restrict e.hom) T := quotientGroupChangeObject (a := a) e P
  have ht : A.torsor.actionOverBase.action = Q.torsor.actionOverBase.action := by
    dsimp only [A, P, quotientGroupChangeObject, quotientGroupChangeInverseObject]
    exact inverseGroupChange_action e Q.torsor
  refine quotientIsoOfNativeArrow A Q {
    base_eq := rfl
    iso := { iso := Iso.refl _, equivariant := ?_ }
    overTest := ?_
    preservesMap := ?_ }
  · change (𝟙 _ ⊗ₘ 𝟙 H.X) ≫ Q.torsor.actionOverBase.action =
      A.torsor.actionOverBase.action ≫ 𝟙 _
    rw [ht]
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  · change 𝟙 _ ≫ Q.torsor.total.hom = Q.torsor.total.hom
    exact Category.id_comp _
  · change 𝟙 _ ≫ Q.map = Q.map
    exact Category.id_comp _

/-- Inverse native group change supplies a preimage for every quotient object. -/
instance quotientGroupChange_essSurj (e : H ≅ G) (T : Scheme.{u}) :
    (quotientGroupChange (a := a) e T).EssSurj where
  mem_essImage Q := ⟨quotientGroupChangeInverseObject (a := a) e Q,
    ⟨quotientGroupChangeInverseIso (a := a) e Q⟩⟩

/-- The actual group-change functor is an equivalence on every original
quotient fiber, with preimages supplied by the inverse native group change. -/
def quotientGroupChangeEquivalence (e : H ≅ G) (T : Scheme.{u}) :
    QuotientObject a T ≌ QuotientObject (a.restrict e.hom) T := by
  letI : (quotientGroupChange (a := a) e T).IsEquivalence := {}
  exact (quotientGroupChange (a := a) e T).asEquivalence

/-- Native group pullback composition is natural on the actual group homomorphisms. -/
theorem groupBaseChangeComp_mapGroup (h : H ⟶ G) {T U : Scheme.{u}}
    (b : T ⟶ S) (f : U ⟶ T) :
    (Over.pullback (f ≫ b)).mapGrp.map h ≫ (groupBaseChangeComp G b f).hom =
      (groupBaseChangeComp H b f).hom ≫
        (Over.pullback f).mapGrp.map ((Over.pullback b).mapGrp.map h) := by
  let n := Functor.mapGrpNatIso (Over.pullbackComp f b) ≪≫
    Functor.mapGrpCompIso (F := Over.pullback b) (G := Over.pullback f)
  exact n.hom.naturality h

/-- Restriction composes on actual action morphisms. -/
private theorem restrict_comp_action {K : Grp (Over S)} (a : RightSchemeAction G X)
    (h : H ⟶ G) (l : K ⟶ H) :
    ((a.restrict h).restrict l).action = (a.restrict (l ≫ h)).action := by
  change (𝟙 X ⊗ₘ l.hom.hom) ≫ (𝟙 X ⊗ₘ h.hom.hom) ≫ a.action =
    (𝟙 X ⊗ₘ (l.hom.hom ≫ h.hom.hom)) ≫ a.action
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Equality of native action morphisms is preserved by restriction. -/
private theorem restrict_congr_action (a c : RightSchemeAction G X) (g : H ⟶ G)
    (h : a.action = c.action) : (a.restrict g).action = (c.restrict g).action :=
  congrArg (fun m => (𝟙 X ⊗ₘ g.hom.hom) ≫ m) h

/-- The native tensorator makes pullback and restriction commute. -/
private theorem baseChange_restrict_action (a : RightSchemeAction G X) (h : H ⟶ G)
    {T : Scheme.{u}} (f : T ⟶ S) :
    ((a.restrict h).baseChange f).action =
      ((a.baseChange f).restrict ((Over.pullback f).mapGrp.map h)).action := by
  let i := a.baseChangeRestrict h f
  have hi : i.iso.hom = 𝟙 (schemeOverBaseChange X f) := rfl
  have hm := i.equivariant
  rw [hi] at hm
  simpa only [id_tensorHom_id, Category.id_comp, Category.comp_id] using hm.symm

/-- An ordinary equality of action morphisms gives the identity equivariant isomorphism. -/
private def identityEquivariantIsoOfActions {K : Grp (Over S)} {Z : Over S}
    (a c : RightSchemeAction K Z) (h : c.action = a.action) : EquivariantIso a c where
  iso := Iso.refl Z
  equivariant := by
    simpa only [Iso.refl_hom, id_tensorHom_id, Category.id_comp, Category.comp_id] using h

/-- The group pullback comparison makes the two native transported actions equal. -/
private theorem changeGroupBaseChange_action (e : H ≅ G) {T U : Scheme.{u}}
    {b : T ⟶ S} (P : RightTorsor G (Over.mk b)) (f : U ⟶ T) :
    ((P.changeGroup e).baseChange f).action.action =
      ((P.baseChange f).changeGroup e).action.action := by
  let A := P.action.baseChange f
  let eb := (Over.pullback b).mapGrp.map e.hom
  let ed := (Over.pullback (f ≫ b)).mapGrp.map e.hom
  let cG := (groupBaseChangeComp G b f).hom
  let cH := (groupBaseChangeComp H b f).hom
  let efb := (Over.pullback f).mapGrp.map eb
  have hn : ed ≫ cG = cH ≫ efb := groupBaseChangeComp_mapGroup e.hom b f
  change (((P.action.restrict eb).baseChange f).restrict cH).action =
    ((A.restrict cG).restrict ed).action
  exact (restrict_congr_action ((P.action.restrict eb).baseChange f) (A.restrict efb) cH
    (baseChange_restrict_action P.action eb f)).trans
      ((restrict_comp_action A efb cH).trans
        ((congrArg (fun h => (A.restrict h).action) hn.symm).trans
          (restrict_comp_action A cG ed).symm))

/-- Actual torsor pullback commutes with transport by a native group
isomorphism. The underlying scheme isomorphism is the identity. -/
def RightTorsor.changeGroupBaseChangeIso (e : H ≅ G) {T U : Scheme.{u}}
    {b : T ⟶ S} (P : RightTorsor G (Over.mk b)) (f : U ⟶ T) :
    RightTorsor.Iso ((P.baseChange f).changeGroup e) ((P.changeGroup e).baseChange f) :=
  identityEquivariantIsoOfActions ((P.baseChange f).changeGroup e).action
    ((P.changeGroup e).baseChange f).action (changeGroupBaseChange_action e P f)

/-- The group-transport pullback comparison retains the native total map. -/
theorem RightTorsor.changeGroupBaseChangeIso_hom (e : H ≅ G) {T U : Scheme.{u}}
    {b : T ⟶ S} (P : RightTorsor G (Over.mk b)) (f : U ⟶ T) :
    (P.changeGroupBaseChangeIso e f).iso.hom = 𝟙 (schemeOverBaseChange P.total f) := rfl

/-- The comparison of quotient objects uses the actual identity of their
native pullback total schemes and their original coefficient maps. -/
def quotientGroupChangePullbackIso (e : H ≅ G) {T U : Scheme.{u}}
    (Q : QuotientObject a T) (f : U ⟶ T) :
    quotientGroupChangeObject e (Q.baseChange f) ≅
      (quotientGroupChangeObject e Q).baseChange f := by
  let A : QuotientObject (a.restrict e.hom) U := quotientGroupChangeObject e (Q.baseChange f)
  let B : QuotientObject (a.restrict e.hom) U := (quotientGroupChangeObject e Q).baseChange f
  let ni := Q.torsor.changeGroupBaseChangeIso e f
  let i : EquivariantIso A.torsor.actionOverBase B.torsor.actionOverBase := by
    dsimp only [A, B, quotientGroupChangeObject, QuotientObject.baseChange]
    unfold RightTorsor.actionOverBase
    exact EquivariantIso.overOriginalBase (f ≫ Q.base) H ni
  have ht : i.iso.hom.left ≫ B.torsor.total.hom = A.torsor.total.hom := by
    dsimp only [i, A, B, quotientGroupChangeObject, QuotientObject.baseChange,
      EquivariantIso.overOriginalBase]
    change 𝟙 _ ≫ pullback.snd Q.torsor.total.hom f = pullback.snd Q.torsor.total.hom f
    exact Category.id_comp _
  have hm : i.iso.hom ≫ B.map = A.map := by
    apply Over.OverMorphism.ext
    dsimp only [i, A, B, quotientGroupChangeObject, QuotientObject.baseChange,
      EquivariantIso.overOriginalBase]
    change 𝟙 _ ≫ (pullback.fst Q.torsor.total.hom f ≫ Q.map.left) =
      pullback.fst Q.torsor.total.hom f ≫ Q.map.left
    exact Category.id_comp _
  let h : A ⟶ B := ⟨rfl, i, ht, hm⟩
  exact quotientIsoOfNativeArrow A B h

/-- This comparison retains the same total-space morphism on every test. -/
theorem quotientGroupChangePullbackIso_hom_left (e : H ≅ G) {T U : Scheme.{u}}
    (Q : QuotientObject a T) (f : U ⟶ T) :
    (quotientGroupChangePullbackIso e Q f).hom.iso.iso.hom.left =
      𝟙 (pullback Q.torsor.total.hom f) := rfl

/-- The native pullback comparison is natural on all original torsor arrows. -/
def quotientGroupChangeNaturality (e : H ≅ G) {T U : Scheme.{u}} (f : U ⟶ T) :
    quotientPullback a f ⋙ quotientGroupChange e U ≅
      quotientGroupChange e T ⋙ quotientPullback (a.restrict e.hom) f :=
  NatIso.ofComponents (fun Q => quotientGroupChangePullbackIso e Q f) (by
    intro P Q h
    apply QuotientObject.Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change (h.baseChange f).iso.iso.hom.left ≫ 𝟙 _ =
      𝟙 _ ≫ ((quotientGroupChangeHom e h).baseChange f).iso.iso.hom.left
    simp only [Category.id_comp, Category.comp_id]
    apply pullback.hom_ext (f := Q.torsor.total.hom) (g := f)
    · exact (h.baseChange_fst f).trans ((quotientGroupChangeHom e h).baseChange_fst f).symm
    · exact (h.baseChange f).overTest.trans
        ((quotientGroupChangeHom e h).baseChange f).overTest.symm)

/-- Abstract quotient-arrow pullback is read on the native total
scheme before any concrete transported torsor is substituted. -/
private theorem quotientHom_baseChange_total {T U : Scheme.{u}}
    {P Q : QuotientObject a T} (h : P ⟶ Q) (f : U ⟶ T) :
    (h.baseChange f).iso.iso.hom.left =
      pullback.lift (pullback.fst P.torsor.total.hom f ≫ h.iso.iso.hom.left)
        (pullback.snd P.torsor.total.hom f) (by
          rw [Category.assoc, h.overTest, pullback.condition]) := by
  apply pullback.hom_ext
  · exact (h.baseChange_fst f).trans (pullback.lift_fst _ _ _).symm
  · exact (h.baseChange f).overTest.trans (pullback.lift_snd _ _ _).symm


/-- An identity native map induces the identity on its scheme
pullback. The map and compatibility proof remain abstract binders. -/
private theorem pullback_lift_identity {W T U : Scheme.{u}} (p : W ⟶ T) (f : U ⟶ T)
    (k : W ⟶ W)
    (w : (pullback.fst p f ≫ k) ≫ p = pullback.snd p f ≫ f)
    (hk : k = 𝟙 W) :
    pullback.lift (pullback.fst p f ≫ k) (pullback.snd p f) w = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [pullback.lift_fst, hk, Category.comp_id, Category.id_comp]
  · simp only [pullback.lift_snd, Category.id_comp]

/-- Pulling back the retained identity torsor comparison is again the
identity on its native pullback total scheme. -/
private theorem quotientGroupChangePullbackIso_baseChange (e : H ≅ G)
    {T U V : Scheme.{u}} (Q : QuotientObject a T) (f : U ⟶ T) (g : V ⟶ U) :
    let A : QuotientObject (a.restrict e.hom) U := quotientGroupChangeObject e (Q.baseChange f)
    let B : QuotientObject (a.restrict e.hom) U := (quotientGroupChangeObject e Q).baseChange f
    let h : A ⟶ B := (quotientGroupChangePullbackIso e Q f).hom
    (@QuotientObject.Hom.baseChange S U V H X (a.restrict e.hom) A B h g).iso.iso.hom.left =
      𝟙 (pullback (pullback.snd Q.torsor.total.hom f) g) := by
  dsimp (config := { proj := false, iota := false, beta := false }) only
  rw [quotientHom_baseChange_total]
  apply pullback_lift_identity
  exact quotientGroupChangePullbackIso_hom_left e Q f


/-- The component functor for group transport, viewed in the native category of categories. -/
private abbrev quotientGroupChangeApp (e : H ≅ G)
    (c : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (quotientPseudofunctor a).obj c ⟶ (quotientPseudofunctor (a.restrict e.hom)).obj c :=
  (quotientGroupChange (a := a) e c.as.unop).toCatHom

/-- The native category-level naturality isomorphism for group transport on each test map. -/
private abbrev quotientGroupChangeNatCat (e : H ≅ G)
    {c d : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : c ⟶ d) :
    (quotientPseudofunctor a).map f ≫ quotientGroupChangeApp e d ≅
      quotientGroupChangeApp e c ≫ (quotientPseudofunctor (a.restrict e.hom)).map f :=
  Cat.Hom.isoMk (quotientGroupChangeNaturality (a := a) e f.as.unop)

/-- The pullback unit comparison is the same native torsor projection
before and after transporting the native action. -/
private theorem quotientGroupChangeNatCat_id (e : H ≅ G)
    (c : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (quotientGroupChangeNatCat e (𝟙 c)).hom ≫
        Bicategory.whiskerLeft (quotientGroupChangeApp e c)
          ((quotientPseudofunctor (a.restrict e.hom)).mapId c).hom =
      Bicategory.whiskerRight ((quotientPseudofunctor a).mapId c).hom
          (quotientGroupChangeApp e c) ≫
        (Bicategory.leftUnitor (quotientGroupChangeApp e c)).hom ≫
        (Bicategory.rightUnitor (quotientGroupChangeApp e c)).inv := by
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

/-- Read the original composition constraint before transporting the acting group. -/
private theorem quotientPF_mapComp_left {c d z : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : c ⟶ d) (g : d ⟶ z) (Q : QuotientObject a c.as.unop) :
    (((quotientPseudofunctor a).mapComp f g).hom.toNatTrans.app Q).iso.iso.hom.left =
      ((Over.pullbackComp g.as.unop f.as.unop).hom.app Q.torsor.total).left := by
  change (inv (quotientPullbackCompComponent Q f.as.unop g.as.unop)).iso.iso.hom.left = _
  rw [quotientHom_inv_total]
  rfl

/-- Three ordinary arrows retain their composite when identity
arrows are inserted between them. The category remains abstract. -/
private theorem threeArrowsIdentity {C : Type*} [Category C] {A B D E : C}
    (p : A ⟶ B) (q : B ⟶ D) (r : D ⟶ E) :
    p ≫ 𝟙 B ≫ q ≫ 𝟙 D ≫ r ≫ 𝟙 E = p ≫ q ≫ r := by
  simp only [Category.id_comp, Category.comp_id]

/-- In Cat, the full bicategorical composition square follows from
its ordinary three-arrow component equation. All functors stay abstract. -/
private theorem catNaturalityCompOfComponents {F K : SchemePF.{u}}
    (A : ∀ c, F.obj c ⟶ K.obj c)
    (N : ∀ {c d} (f : c ⟶ d), F.map f ≫ A d ≅ A c ≫ K.map f)
    {c d z : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : c ⟶ d) (g : d ⟶ z)
    (h : ∀ Q : F.obj c,
      (N (f ≫ g)).hom.toNatTrans.app Q ≫
          (K.mapComp f g).hom.toNatTrans.app ((A c).toFunctor.obj Q) =
        (A z).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app Q) ≫
          (N g).hom.toNatTrans.app ((F.map f).toFunctor.obj Q) ≫
          (K.map g).toFunctor.map ((N f).hom.toNatTrans.app Q)) :
    (N (f ≫ g)).hom ≫ Bicategory.whiskerLeft (A c) (K.mapComp f g).hom =
      Bicategory.whiskerRight (F.mapComp f g).hom (A z) ≫
        (Bicategory.associator (F.map f) (F.map g) (A z)).hom ≫
        Bicategory.whiskerLeft (F.map f) (N g).hom ≫
        (Bicategory.associator (F.map f) (A d) (K.map g)).inv ≫
        Bicategory.whiskerRight (N f).hom (K.map g) ≫
        (Bicategory.associator (A c) (K.map f) (K.map g)).hom := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext Q
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
    CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app]
  exact (h Q).trans (threeArrowsIdentity
    ((A z).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app Q))
    ((N g).hom.toNatTrans.app ((F.map f).toFunctor.obj Q))
    ((K.map g).toFunctor.map ((N f).hom.toNatTrans.app Q))).symm


/-- Read a composite in the quotient fiber on its original scheme arrows. -/
private theorem quotient_composite_ext {T : Scheme.{u}} {A B C D E : QuotientObject a T}
    (p : A ⟶ B) (q : B ⟶ E) (r : A ⟶ C) (s : C ⟶ D) (t : D ⟶ E)
    (h : p.iso.iso.hom.left ≫ q.iso.iso.hom.left =
      r.iso.iso.hom.left ≫ s.iso.iso.hom.left ≫ t.iso.iso.hom.left) :
    p ≫ q = r ≫ s ≫ t := by
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact h

/-- Closes the total-map equation for the composition comparison once all three comparisons have
been identified with identities. -/
private theorem comp_identities {C : Type*} [Category C] {A B : C} (k : A ⟶ B) :
    𝟙 A ≫ k = k ≫ 𝟙 B ≫ 𝟙 B := by simp

/-- Reads the total map of a quotient morphism after changing the acting group. -/
private theorem groupChangeApp_map_total (e : H ≅ G)
    (c : LocallyDiscrete (Scheme.{u})ᵒᵖ) {P Q : QuotientObject a c.as.unop} (h : P ⟶ Q) :
    ((quotientGroupChangeApp e c).toFunctor.map h).iso.iso.hom.left = h.iso.iso.hom.left := rfl

/-- Identifies the total map of the group-change comparison with the identity on the pullback
torsor. -/
private theorem groupChangeNatCat_total (e : H ≅ G)
    {c d : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : c ⟶ d) (Q : QuotientObject a c.as.unop) :
    ((quotientGroupChangeNatCat e f).hom.toNatTrans.app Q).iso.iso.hom.left =
      𝟙 (pullback Q.torsor.total.hom f.as.unop) :=
  quotientGroupChangePullbackIso_hom_left e Q f.as.unop

/-- Reads the total map after a second base change in the composition law for group change. -/
private theorem groupChangeNatCat_map_total (e : H ≅ G)
    {c d z : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : c ⟶ d) (g : d ⟶ z)
    (Q : QuotientObject a c.as.unop) :
    (((quotientPseudofunctor (a.restrict e.hom)).map g).toFunctor.map
      ((quotientGroupChangeNatCat e f).hom.toNatTrans.app Q)).iso.iso.hom.left =
        𝟙 (pullback (pullback.snd Q.torsor.total.hom f.as.unop) g.as.unop) :=
  quotientGroupChangePullbackIso_baseChange e Q f.as.unop g.as.unop

/-- The pullback composition comparison has the same native total map;
the new comparisons are identities of the retained torsors. -/
private theorem quotientGroupChangeNatCat_comp (e : H ≅ G)
    {c d z : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : c ⟶ d) (g : d ⟶ z) :
    (quotientGroupChangeNatCat e (f ≫ g)).hom ≫
        Bicategory.whiskerLeft (quotientGroupChangeApp e c)
          ((quotientPseudofunctor (a.restrict e.hom)).mapComp f g).hom =
      Bicategory.whiskerRight ((quotientPseudofunctor a).mapComp f g).hom
          (quotientGroupChangeApp e z) ≫
        (Bicategory.associator ((quotientPseudofunctor a).map f)
          ((quotientPseudofunctor a).map g) (quotientGroupChangeApp e z)).hom ≫
        Bicategory.whiskerLeft ((quotientPseudofunctor a).map f)
          (quotientGroupChangeNatCat e g).hom ≫
        (Bicategory.associator ((quotientPseudofunctor a).map f)
          (quotientGroupChangeApp e d) ((quotientPseudofunctor (a.restrict e.hom)).map g)).inv ≫
        Bicategory.whiskerRight (quotientGroupChangeNatCat e f).hom
          ((quotientPseudofunctor (a.restrict e.hom)).map g) ≫
        (Bicategory.associator (quotientGroupChangeApp e c)
          ((quotientPseudofunctor (a.restrict e.hom)).map f) ((quotientPseudofunctor (a.restrict e.hom)).map g)).hom := by
  apply catNaturalityCompOfComponents (quotientGroupChangeApp (a := a) e)
    (fun f => quotientGroupChangeNatCat (a := a) e f) f g
  intro Q
  apply quotient_composite_ext
  rw [groupChangeNatCat_total, groupChangeApp_map_total, groupChangeNatCat_total,
    groupChangeNatCat_map_total, quotientPF_mapComp_left, quotientPF_mapComp_left]
  exact comp_identities (C := Scheme.{u}) ((Over.pullbackComp g.as.unop f.as.unop).hom.app Q.torsor.total).left



/-- A native group isomorphism induces the actual natural
transformation on torsor quotients, including native pullback coherence. -/
def quotientGroupChangeTransformation (e : H ≅ G) :
    (quotientPseudofunctor a).StrongTrans (quotientPseudofunctor (a.restrict e.hom)) where
  app c := quotientGroupChangeApp e c
  naturality f := quotientGroupChangeNatCat e f
  naturality_naturality cell := by
    obtain rfl := obj_ext_of_isDiscrete cell
    rw [show cell = 𝟙 _ from Subsingleton.elim _ _]
    simp
  naturality_id c := quotientGroupChangeNatCat_id e c
  naturality_comp f g := quotientGroupChangeNatCat_comp e f g


/-- Isomorphic native acting groups have naturally equivalent actual torsor
quotients. The component functor still retains every original torsor arrow. -/
def quotientGroupChangePseudofunctorEquivalence (e : H ≅ G) :
    Bicategory.Equivalence (quotientPseudofunctor a) (quotientPseudofunctor (a.restrict e.hom)) :=
  SchemeDescent.PseudofunctorEquivalenceOfFibers.equivalence
    (quotientGroupChangeTransformation (a := a) e)
    (fun c => quotientGroupChangeEquivalence (a := a) e c.as.unop) (fun _ => Iso.refl _)


/-- Composition of natural equivalences keeps their specified actual
forward transformations and composes their proved comparison isomorphisms. -/
def composeSchemePFEquivalences {F G H : SchemePF.{u}}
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

/-- Equality of arrows in an actual represented fiber is read in
its underlying discrete category, without unfolding transformation data. -/
private theorem representedSchemeFiber_hom_ext (U : Scheme.{u})
    (c : LocallyDiscrete (Scheme.{u})ᵒᵖ) {x y : (representedScheme U).obj c}
    (f g : x ⟶ y) : f = g :=
  @Subsingleton.elim (x.down ⟶ y.down) inferInstance f g

/-- A native scheme isomorphism cancels on its actual test-point
transformations, including the natural modification over all test schemes. -/
def representedSchemeIsoRoundtrip {U V : Scheme.{u}} (e : U ≅ V) :
    TransIso (Pseudofunctor.StrongTrans.vcomp
      (representedSchemeMap e.hom) (representedSchemeMap e.inv))
      (𝟙 (representedScheme U)) :=
  Pseudofunctor.StrongTrans.isoMk (fun c => Cat.Hom.isoMk
    (NatIso.ofComponents (fun x => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      change (x.down.as ≫ e.hom) ≫ e.inv = x.down.as
      rw [Category.assoc, e.hom_inv_id, Category.comp_id])) (by
        intro x y f
        exact representedSchemeFiber_hom_ext U c _ _))) (by
    intro c d f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact representedSchemeFiber_hom_ext U d _ _)

/-- Ordinary isomorphisms of the native acting group and acted-on scheme,
with the actual action square. No quotient equivalence is input data. -/
structure QuotientPresentationIso {S : Scheme.{u}} {G H : Grp (Over S)}
    {X Y : Over S} (a : RightSchemeAction G X) (b : RightSchemeAction H Y) where
  group : H ≅ G
  target : EquivariantIso (a.restrict group.hom) b

/-- The original base is terminal in its slice category. -/
private theorem overPoint_hom_ext {A : Over S} (f g : A ⟶ Over.mk (𝟙 S)) : f = g := by
  apply Over.OverMorphism.ext
  simpa only [Functor.id_map, Over.mk_hom, Category.comp_id] using f.w.trans g.w.symm

/-- A genuine acted-on scheme isomorphism to the base gives the point
presentation, with equivariance forced by the actual terminal scheme. -/
def quotientPointPresentationIso (a : RightSchemeAction G X) (e : H ≅ G)
    (j : X ≅ Over.mk (𝟙 S)) : QuotientPresentationIso a (pointAction H) where
  group := e
  target := { iso := j, equivariant := overPoint_hom_ext _ _ }

/-- A proved trivial native action transports across actual group and
scheme isomorphisms to the native trivial action on the target scheme. -/
def quotientTrivialPresentationIso {Y : Over S} (a : RightSchemeAction G X)
    (e : H ≅ G) (j : X ≅ Y)
    (ha : a.action = CartesianMonoidalCategory.fst X G.X) :
    QuotientPresentationIso a (trivialAction H Y) where
  group := e
  target := {
    iso := j
    equivariant := by
      change (j.hom ⊗ₘ 𝟙 H.X) ≫ CartesianMonoidalCategory.fst Y H.X =
        (𝟙 X ⊗ₘ e.hom.hom.hom) ≫ a.action ≫ j.hom
      rw [ha]
      simp only [CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_fst_assoc, Category.id_comp] }


/-- Actual isomorphic presentations give naturally equivalent torsor
quotients on all schemes, by the constructed group and target transports. -/
def quotientPresentationEquivalence {Y : Over S} {b : RightSchemeAction H Y}
    (e : QuotientPresentationIso a b) :
    Bicategory.Equivalence (quotientPseudofunctor a) (quotientPseudofunctor b) :=
  composeSchemePFEquivalences
    (quotientGroupChangePseudofunctorEquivalence (a := a) e.group)
    (quotientTargetChangePseudofunctorEquivalence e.target)

/-- Presentation transport retains the original coefficient-base map. -/
theorem quotientPresentationEquivalence_base {Y : Over S} {b : RightSchemeAction H Y}
    (e : QuotientPresentationIso a b) {T : Scheme.{u}} (Q : QuotientObject a T) :
    (((quotientPresentationEquivalence e).hom.app (.mk (op T))).toFunctor.obj Q).base =
      Q.base := rfl

/-- Presentation transport retains the original total scheme over the test scheme. -/
theorem quotientPresentationEquivalence_total {Y : Over S} {b : RightSchemeAction H Y}
    (e : QuotientPresentationIso a b) {T : Scheme.{u}} (Q : QuotientObject a T) :
    (((quotientPresentationEquivalence e).hom.app (.mk (op T))).toFunctor.obj Q).torsor.total =
      Q.torsor.total := rfl

/-- Its coefficient morphism is the original morphism followed by the
selected actual equivariant scheme isomorphism. -/
theorem quotientPresentationEquivalence_map {Y : Over S} {b : RightSchemeAction H Y}
    (e : QuotientPresentationIso a b) {T : Scheme.{u}} (Q : QuotientObject a T) :
    (((quotientPresentationEquivalence e).hom.app (.mk (op T))).toFunctor.obj Q).map =
      Q.map ≫ e.target.iso.hom := rfl

/-- Every original total-space isomorphism is retained on the quotient arrows. -/
theorem quotientPresentationEquivalence_hom {Y : Over S} {b : RightSchemeAction H Y}
    (e : QuotientPresentationIso a b) {T : Scheme.{u}} {P Q : QuotientObject a T}
    (h : P ⟶ Q) :
    (((quotientPresentationEquivalence e).hom.app (.mk (op T))).toFunctor.map h).iso.iso =
      h.iso.iso := rfl

end

end SHIGURE.StackGeometry
