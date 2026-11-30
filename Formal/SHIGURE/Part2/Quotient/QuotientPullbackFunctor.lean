import Formal.SHIGURE.Part2.Quotient.QuotientPullback

/-! # Quotient pullback functors on all test schemes

The actual pullback torsor and its projection induce pullback of
quotient objects and of equivariant torsor isomorphisms.

## Implementation notes

Every quotient comparison is characterized by its total-space map and
its pullback projections. Native scheme fiber products supply identity
and composition comparisons; none is additional quotient-object data.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

/-- Projection from the actual pullback torsor is equivariant for the
original group over its original coefficient base. -/
theorem RightTorsor.baseChangeProjection_equivariant {S T U : Scheme.{u}}
    {G : Grp (Over S)} {b : T ⟶ S} (P : RightTorsor G (Over.mk b)) (f : U ⟶ T) :
    ((P.baseChangeProjection f) ⊗ₘ 𝟙 G.X) ≫ P.actionOverBase.action =
      (P.baseChange f).actionOverBase.action ≫ P.baseChangeProjection f := by
  let D := (P.baseChange f).totalOverBase ⊗ G.X
  let x : D ⟶ (P.baseChange f).totalOverBase := CartesianMonoidalCategory.fst _ _
  let g : D ⟶ G.X := CartesianMonoidalCategory.snd _ _
  let h := x.left ≫ (P.baseChange f).total.hom
  let V : Over U := Over.mk h
  let xv : V ⟶ (P.baseChange f).total := Over.homMk x.left rfl
  let gs : (Over.map (f ≫ b)).obj V ⟶ G.X := Over.homMk g.left (by
    change g.left ≫ G.X.hom = (x.left ≫ (P.baseChange f).total.hom) ≫ (f ≫ b)
    exact g.w.trans (by
      simpa only [RightTorsor.totalOverBase, Over.mk_hom, Category.assoc] using x.w.symm))
  let gv := (groupBaseChangePoints G (f ≫ b) V).symm gs
  have hp := P.baseChange_projection_points f V xv gv
  have hn := congrArg (fun z => z.left)
    ((P.baseChange f).actionOverBase_points V xv gv)
  have hg : groupBaseChangePoints G (f ≫ b) V gv = gs :=
    (groupBaseChangePoints G (f ≫ b) V).apply_symm_apply gs
  simp only [Over.mk_hom] at hn
  rw [hg] at hp hn
  have hu : (CartesianMonoidalCategory.lift ((Over.map (f ≫ b)).map xv) gs).left =
      𝟙 D.left := by
    change pullback.lift x.left g.left (x.w.trans g.w.symm) = 𝟙 D.left
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.id_comp]
      rfl
    · simp only [pullback.lift_snd, Category.id_comp]
      rfl
  simp only [Over.comp_left, Over.map_map_left, hu] at hn
  have hn' : (P.baseChange f).actionOverBase.action.left =
      (CartesianMonoidalCategory.lift xv gv ≫ (P.baseChange f).action.action).left :=
    (Category.id_comp _).symm.trans hn
  apply Over.OverMorphism.ext
  change ((P.baseChangeProjection f) ⊗ₘ 𝟙 G.X).left ≫ P.actionOverBase.action.left =
    (P.baseChange f).actionOverBase.action.left ≫ (P.baseChangeProjection f).left
  rw [hn']
  change _ = (CartesianMonoidalCategory.lift xv gv ≫ (P.baseChange f).action.action).left ≫
    pullback.fst P.total.hom f
  rw [hp]
  apply congrArg (fun z => z ≫ P.actionOverBase.action.left)
  apply pullback.hom_ext
  · have hl := congrArg (fun z => z.left)
      (CartesianMonoidalCategory.tensorHom_fst (P.baseChangeProjection f) (𝟙 G.X))
    have hr := congrArg (fun z => z.left)
      (CartesianMonoidalCategory.lift_fst
        (((Over.map (f ≫ b)).map xv) ≫ P.baseChangeProjection f) gs)
    exact hl.trans hr.symm
  · have hl := congrArg (fun z => z.left)
      (CartesianMonoidalCategory.tensorHom_snd (P.baseChangeProjection f) (𝟙 G.X))
    have hr := congrArg (fun z => z.left)
      (CartesianMonoidalCategory.lift_snd
        (((Over.map (f ≫ b)).map xv) ≫ P.baseChangeProjection f) gs)
    simpa only [Over.comp_left, Over.id_left, Category.comp_id] using hl.trans hr.symm

/-- Actual pullback of a quotient object keeps the composite coefficient
base map and composes its equivariant map with the torsor projection. -/
def QuotientObject.baseChange {S T U : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action T) (f : U ⟶ T) :
    QuotientObject action U where
  base := f ≫ P.base
  torsor := P.torsor.baseChange f
  map := P.torsor.baseChangeProjection f ≫ P.map
  equivariant := by
    rw [← Category.id_comp (𝟙 G.X), ← tensorHom_comp_tensorHom,
      Category.assoc, P.equivariant, ← Category.assoc,
      P.torsor.baseChangeProjection_equivariant f, Category.assoc]

/-- Equivariance over the original coefficient base reflects the native
equivariance over the intermediate test scheme. -/
def EquivariantIso.ofOverOriginalBase {S T : Scheme.{u}} (b : T ⟶ S)
    (G : Grp (Over S)) {X Y : Over T}
    {a : RightSchemeAction (groupBaseChange G b) X}
    {c : RightSchemeAction (groupBaseChange G b) Y} (e : X ≅ Y)
    (he : ((Over.map b).map e.hom ⊗ₘ 𝟙 G.X) ≫
      (actionOverOriginalBase b G Y c).action =
        (actionOverOriginalBase b G X a).action ≫ (Over.map b).map e.hom) :
    EquivariantIso a c where
  iso := e
  equivariant := by
    let D := X ⊗ (groupBaseChange G b).X
    let x : D ⟶ X := CartesianMonoidalCategory.fst _ _
    let g : D ⟶ (groupBaseChange G b).X := CartesianMonoidalCategory.snd _ _
    have h := congrArg (fun z => CartesianMonoidalCategory.lift
      ((Over.map b).map x) (groupBaseChangePoints G b D g) ≫ z) he
    simp only [CartesianMonoidalCategory.lift_map_assoc,
      Category.comp_id] at h
    rw [← (Over.map b).map_comp,
      actionOverOriginalBase_points b G Y c D (x ≫ e.hom) g] at h
    rw [← Category.assoc, actionOverOriginalBase_points b G X a D x g,
      ← (Over.map b).map_comp] at h
    have h' := congrArg (fun z => z.left) h
    simp only [Over.map_map_left] at h'
    apply Over.OverMorphism.ext
    have hx : CartesianMonoidalCategory.lift x g = 𝟙 D :=
      CartesianMonoidalCategory.lift_fst_snd
    have hx' : CartesianMonoidalCategory.lift (x ≫ e.hom) g =
        (e.hom ⊗ₘ 𝟙 (groupBaseChange G b).X) := by
      simpa only [Category.comp_id, hx, Category.id_comp] using
        (CartesianMonoidalCategory.lift_map x g e.hom (𝟙 (groupBaseChange G b).X)).symm
    simpa only [hx, hx', Category.id_comp, Over.comp_left] using h'

/-- The native restriction constructor is the action on a torsor viewed
over its original coefficient scheme; this API exposes only that comparison. -/
theorem RightTorsor.actionOverBase_eq {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) :
    P.actionOverBase = actionOverOriginalBase T.hom G P.total P.action := by
  unfold RightTorsor.actionOverBase
  rfl

/-- The actual action morphism can be read through the native restriction
constructor without transporting its underlying scheme. -/
theorem RightTorsor.actionOverBase_action {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) : P.actionOverBase.action =
      (actionOverOriginalBase T.hom G P.total P.action).action :=
  congrArg RightSchemeAction.action P.actionOverBase_eq

/-- Pullback of a quotient arrow is the actual pullback of its
scheme isomorphism, with its native equivariance reflected and pulled back. -/
def QuotientObject.Hom.baseChange {S T U : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {P Q : QuotientObject action T}
    (e : P ⟶ Q) (f : U ⟶ T) : P.baseChange f ⟶ Q.baseChange f := by
  obtain ⟨pb, pt, pm, pe⟩ := P
  obtain ⟨qb, qt, qm, qe⟩ := Q
  have hb : pb = qb := e.base_eq
  subst qb
  let et : pt.total ≅ qt.total := Over.isoMk ((Over.forget S).mapIso e.iso.iso) e.overTest
  have he : ((Over.map pb).map et.hom ⊗ₘ 𝟙 G.X) ≫
      (actionOverOriginalBase pb G qt.total qt.action).action =
      (actionOverOriginalBase pb G pt.total pt.action).action ≫ (Over.map pb).map et.hom := by
    have h := e.iso.equivariant
    simpa only [RightTorsor.actionOverBase_action] using h
  let en := EquivariantIso.ofOverOriginalBase pb G et he
  let eb := (en.baseChange f).restrict (groupBaseChangeComp G pb f).hom
  let es := eb.overOriginalBase (f ≫ pb) G
  refine { base_eq := rfl, iso := ?_, overTest := ?_, preservesMap := ?_ }
  · exact {
      iso := es.iso
      equivariant := by
        simpa only [RightTorsor.actionOverBase_action] using es.equivariant }
  · change eb.iso.hom.left ≫ pullback.snd qt.total.hom f = pullback.snd pt.total.hom f
    exact pullback.lift_snd _ _ _
  · apply Over.OverMorphism.ext
    change (en.baseChange f).iso.hom.left ≫
      (pullback.fst qt.total.hom f ≫ qm.left) =
        pullback.fst pt.total.hom f ≫ pm.left
    rw [← Category.assoc]
    change (pullback.lift (pullback.fst pt.total.hom f ≫ et.hom.left)
      (pullback.snd pt.total.hom f) _ ≫ pullback.fst qt.total.hom f) ≫ qm.left = _
    rw [pullback.lift_fst, Category.assoc]
    have hp := congrArg (fun z => z.left) e.preservesMap
    exact congrArg (fun z => pullback.fst pt.total.hom f ≫ z) hp

/-- A pulled-back quotient arrow commutes with the original total-space
projection. This characterizes its scheme map together with `overTest`. -/
@[reassoc] theorem QuotientObject.Hom.baseChange_fst {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    {P Q : QuotientObject action T} (e : P ⟶ Q) (f : U ⟶ T) :
    (e.baseChange f).iso.iso.hom.left ≫ pullback.fst Q.torsor.total.hom f =
      pullback.fst P.torsor.total.hom f ≫ e.iso.iso.hom.left := by
  obtain ⟨pb, pt, pm, pe⟩ := P
  obtain ⟨qb, qt, qm, qe⟩ := Q
  have hb : pb = qb := e.base_eq
  subst qb
  exact pullback.lift_fst _ _ _

/-- Actual pullback of quotient torsors and all their equivariant
scheme isomorphisms gives the quotient fiber functor on every scheme map. -/
def quotientPullback {S T U : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (f : U ⟶ T) :
    QuotientObject action T ⥤ QuotientObject action U where
  obj P := P.baseChange f
  map e := e.baseChange f
  map_id P := by
    apply QuotientObject.Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [QuotientObject.Hom.baseChange_fst]
      change pullback.fst P.torsor.total.hom f ≫ 𝟙 _ = 𝟙 _ ≫ pullback.fst P.torsor.total.hom f
      simp only [Category.comp_id, Category.id_comp]
    · simpa only [Over.id_left, Category.id_comp] using
        ((𝟙 P : P ⟶ P).baseChange f).overTest
  map_comp e l := by
    apply QuotientObject.Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change _ = (e.baseChange f).iso.iso.hom.left ≫
        (l.baseChange f).iso.iso.hom.left ≫ _
      rw [QuotientObject.Hom.baseChange_fst, QuotientObject.Hom.baseChange_fst,
        ← Category.assoc, QuotientObject.Hom.baseChange_fst, Category.assoc]
      rfl
    · change _ = (e.baseChange f).iso.iso.hom.left ≫
        (l.baseChange f).iso.iso.hom.left ≫ _
      have hl := (l.baseChange f).overTest
      have he := (e.baseChange f).overTest
      change (l.baseChange f).iso.iso.hom.left ≫ pullback.snd _ f = pullback.snd _ f at hl
      change (e.baseChange f).iso.iso.hom.left ≫ pullback.snd _ f = pullback.snd _ f at he
      rw [hl, he]
      exact ((e ≫ l).baseChange f).overTest

/-- The original-base torsor action preserves the actual map to the test
scheme. This follows from the native action being a morphism in its slice. -/
theorem RightTorsor.actionOverBase_overTest {S : Scheme.{u}} {G : Grp (Over S)}
    {T : Over S} (P : RightTorsor G T) :
    P.actionOverBase.action.left ≫ P.total.hom =
      (CartesianMonoidalCategory.fst P.totalOverBase G.X).left ≫ P.total.hom := by
  let D := P.totalOverBase ⊗ G.X
  let x : D ⟶ P.totalOverBase := CartesianMonoidalCategory.fst _ _
  let g : D ⟶ G.X := CartesianMonoidalCategory.snd _ _
  let V : Over T.left := Over.mk (x.left ≫ P.total.hom)
  let xv : V ⟶ P.total := Over.homMk x.left rfl
  let gs : (Over.map T.hom).obj V ⟶ G.X := Over.homMk g.left (by
    exact g.w.trans (by
      simpa only [RightTorsor.totalOverBase, Over.mk_hom, Category.assoc] using x.w.symm))
  let gv := (groupBaseChangePoints G T.hom V).symm gs
  have hn := congrArg (fun z => z.left) (P.actionOverBase_points V xv gv)
  rw [(groupBaseChangePoints G T.hom V).apply_symm_apply gs] at hn
  have hu : (CartesianMonoidalCategory.lift ((Over.map T.hom).map xv) gs).left =
      𝟙 D.left := by
    change pullback.lift x.left g.left (x.w.trans g.w.symm) = 𝟙 D.left
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.id_comp]
      rfl
    · simp only [pullback.lift_snd, Category.id_comp]
      rfl
  simp only [Over.comp_left, Over.map_map_left, hu] at hn
  have hn' : P.actionOverBase.action.left =
      (CartesianMonoidalCategory.lift xv gv ≫ P.action.action).left :=
    (Category.id_comp _).symm.trans hn
  rw [hn']
  exact (CartesianMonoidalCategory.lift xv gv ≫ P.action.action).w

/-- Equivariance into a pulled-back torsor is determined by its two
actual scheme projections. This is the universal property used for the
canonical identity and composition comparisons. -/
theorem RightTorsor.baseChangeLift_equivariant {S T U : Scheme.{u}} {G : Grp (Over S)}
    {b : T ⟶ S} {c : U ⟶ S} (P : RightTorsor G (Over.mk b))
    (Q : RightTorsor G (Over.mk c)) (f : U ⟶ T)
    (l : Q.totalOverBase ⟶ (P.baseChange f).totalOverBase)
    (m : Q.totalOverBase ⟶ P.totalOverBase)
    (hm : (m ⊗ₘ 𝟙 G.X) ≫ P.actionOverBase.action = Q.actionOverBase.action ≫ m)
    (hf : l.left ≫ pullback.fst P.total.hom f = m.left)
    (ht : l.left ≫ pullback.snd P.total.hom f = Q.total.hom) :
    (l ⊗ₘ 𝟙 G.X) ≫ (P.baseChange f).actionOverBase.action =
      Q.actionOverBase.action ≫ l := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have he := congrArg (fun z => z.left) (P.baseChangeProjection_equivariant f)
    have hm' := congrArg (fun z => z.left) hm
    change (l ⊗ₘ 𝟙 G.X).left ≫ (P.baseChange f).actionOverBase.action.left ≫
      pullback.fst P.total.hom f = _
    change (P.baseChangeProjection f ⊗ₘ 𝟙 G.X).left ≫ P.actionOverBase.action.left =
      (P.baseChange f).actionOverBase.action.left ≫ pullback.fst P.total.hom f at he
    rw [← he]
    simp only [Over.comp_left] at hm'
    simp only [Over.comp_left, Category.assoc]
    have hl : (l ⊗ₘ 𝟙 G.X).left ≫ (P.baseChangeProjection f ⊗ₘ 𝟙 G.X).left =
        (m ⊗ₘ 𝟙 G.X).left := by
      have hh : l ≫ P.baseChangeProjection f = m := by apply Over.OverMorphism.ext; exact hf
      have h := tensorHom_comp_tensorHom l (𝟙 G.X) (P.baseChangeProjection f) (𝟙 G.X)
      simpa only [Category.comp_id, hh, Over.comp_left] using congrArg (fun z => z.left) h
    rw [← Category.assoc, hl, hm', hf]
  · change (l ⊗ₘ 𝟙 G.X).left ≫ (P.baseChange f).actionOverBase.action.left ≫
      pullback.snd P.total.hom f =
      Q.actionOverBase.action.left ≫ l.left ≫ pullback.snd P.total.hom f
    have ho := (P.baseChange f).actionOverBase_overTest
    change (P.baseChange f).actionOverBase.action.left ≫ pullback.snd P.total.hom f =
      (CartesianMonoidalCategory.fst (P.baseChange f).totalOverBase G.X).left ≫
        pullback.snd P.total.hom f at ho
    rw [ht, ho, Q.actionOverBase_overTest]
    have h := congrArg (fun z => z.left)
      (CartesianMonoidalCategory.tensorHom_fst l (𝟙 G.X))
    simp only [Over.comp_left] at h
    rw [← Category.assoc, h, Category.assoc, ht]

/-- The canonical identity comparison uses the actual pullback projection,
which is an isomorphism when the test map is the identity. -/
def quotientPullbackIdComponent {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action T) :
    P.baseChange (𝟙 T) ⟶ P := by
  haveI : IsIso (P.torsor.baseChangeProjection (𝟙 T)) := by
    haveI : IsIso ((Over.forget S).map (P.torsor.baseChangeProjection (𝟙 T))) :=
      inferInstanceAs (IsIso (pullback.fst P.torsor.total.hom (𝟙 T)))
    exact isIso_of_reflects_iso _ (Over.forget S)
  exact {
    base_eq := Category.id_comp _
    iso := {
      iso := asIso (P.torsor.baseChangeProjection (𝟙 T))
      equivariant := P.torsor.baseChangeProjection_equivariant (𝟙 T) }
    overTest := by
      change pullback.fst P.torsor.total.hom (𝟙 T) ≫ P.torsor.total.hom =
        pullback.snd P.torsor.total.hom (𝟙 T)
      simpa only [Category.comp_id] using
        (pullback.condition (f := P.torsor.total.hom) (g := 𝟙 T))
    preservesMap := rfl }

/-- The actual identity pullback comparison is natural on the full
quotient torsor groupoid. -/
def quotientPullbackId {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) :
    quotientPullback action (𝟙 T) ≅ 𝟭 (QuotientObject action T) :=
  NatIso.ofComponents (fun P => asIso (quotientPullbackIdComponent P)) (by
    intro P Q e
    apply QuotientObject.Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    exact e.baseChange_fst (𝟙 T))

/-- The inverse native composition comparison preserves the full
projection to the original total scheme. -/
private theorem native_pullbackComp_inv_fst {S T U : Scheme.{u}} (b : T ⟶ S)
    (f : U ⟶ T) (X : Over S) :
    ((Over.pullbackComp f b).inv.app X).left ≫ pullback.fst X.hom (f ≫ b) =
      pullback.fst (pullback.snd X.hom b) f ≫ pullback.fst X.hom b := by
  apply (cancel_epi ((Over.pullbackComp f b).hom.app X).left).mp
  rw [← Category.assoc]
  have hid := congrArg (fun z => z.left) ((Over.pullbackComp f b).app X).hom_inv_id
  change ((Over.pullbackComp f b).hom.app X).left ≫
    ((Over.pullbackComp f b).inv.app X).left = 𝟙 _ at hid
  rw [hid, Category.id_comp]
  exact (schemePullbackComp_fst_fst b f X).symm

/-- Composition of equivariant morphisms in a fixed native action category. -/
private theorem equivariant_comp {S : Scheme.{u}} {G : Grp (Over S)} {X Y Z : Over S}
    (a : RightSchemeAction G X) (b : RightSchemeAction G Y) (c : RightSchemeAction G Z)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (f ⊗ₘ 𝟙 G.X) ≫ b.action = a.action ≫ f)
    (hg : (g ⊗ₘ 𝟙 G.X) ≫ c.action = b.action ≫ g) :
    ((f ≫ g) ⊗ₘ 𝟙 G.X) ≫ c.action = a.action ≫ (f ≫ g) := by
  calc
    ((f ≫ g) ⊗ₘ 𝟙 G.X) ≫ c.action =
        (f ⊗ₘ 𝟙 G.X) ≫ (g ⊗ₘ 𝟙 G.X) ≫ c.action := by
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (f ⊗ₘ 𝟙 G.X) ≫ b.action ≫ g := by rw [hg]
    _ = a.action ≫ (f ≫ g) := by
      rw [← Category.assoc (f ⊗ₘ 𝟙 G.X) b.action g, hf, Category.assoc]

/-- The canonical quotient composition comparison is the inverse native
scheme pullback comparison. Equivariance is forced by the two projections. -/
def quotientPullbackCompComponent {S T U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action T)
    (f : U ⟶ T) (g : V ⟶ U) : (P.baseChange f).baseChange g ⟶ P.baseChange (g ≫ f) := by
  let e := ((Over.pullbackComp g f).app P.torsor.total).symm
  let es : ((P.baseChange f).baseChange g).torsor.totalOverBase ≅
      (P.baseChange (g ≫ f)).torsor.totalOverBase :=
    Over.isoMk ((Over.forget V).mapIso e) (by
      change e.hom.left ≫
        (pullback.snd P.torsor.total.hom (g ≫ f) ≫ ((g ≫ f) ≫ P.base)) =
        pullback.snd (pullback.snd P.torsor.total.hom f) g ≫ (g ≫ (f ≫ P.base))
      have he : e.hom.left ≫ pullback.snd P.torsor.total.hom (g ≫ f) =
          pullback.snd (pullback.snd P.torsor.total.hom f) g := e.hom.w
      rw [← Category.assoc e.hom.left, he]
      simp only [Category.assoc])
  let m := (P.torsor.baseChange f).baseChangeProjection g ≫ P.torsor.baseChangeProjection f
  have hm : (m ⊗ₘ 𝟙 G.X) ≫ P.torsor.actionOverBase.action =
      ((P.torsor.baseChange f).baseChange g).actionOverBase.action ≫ m :=
    equivariant_comp _ _ _ _ _
      ((P.torsor.baseChange f).baseChangeProjection_equivariant g)
      (P.torsor.baseChangeProjection_equivariant f)
  have hf : es.hom.left ≫ pullback.fst P.torsor.total.hom (g ≫ f) = m.left :=
    native_pullbackComp_inv_fst f g P.torsor.total
  have ht : es.hom.left ≫ pullback.snd P.torsor.total.hom (g ≫ f) =
      pullback.snd (pullback.snd P.torsor.total.hom f) g := e.hom.w
  exact {
    base_eq := (Category.assoc g f P.base).symm
    iso := {
      iso := es
      equivariant := P.torsor.baseChangeLift_equivariant
        ((P.torsor.baseChange f).baseChange g) (g ≫ f) es.hom m hm hf ht }
    overTest := ht
    preservesMap := by
      apply Over.OverMorphism.ext
      change es.hom.left ≫ (pullback.fst P.torsor.total.hom (g ≫ f) ≫ P.map.left) =
        pullback.fst (pullback.snd P.torsor.total.hom f) g ≫
          (pullback.fst P.torsor.total.hom f ≫ P.map.left)
      rw [← Category.assoc es.hom.left, hf]
      exact Category.assoc _ _ _ }

/-- The quotient composition component retains the original total-space
projection, which also determines its coherence equations. -/
@[reassoc] theorem quotientPullbackCompComponent_fst {S T U V : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    (P : QuotientObject action T) (f : U ⟶ T) (g : V ⟶ U) :
    (quotientPullbackCompComponent P f g).iso.iso.hom.left ≫
      pullback.fst P.torsor.total.hom (g ≫ f) =
      pullback.fst (pullback.snd P.torsor.total.hom f) g ≫
        pullback.fst P.torsor.total.hom f :=
  native_pullbackComp_inv_fst f g P.torsor.total

/-- Two quotient arrows into an actual pullback are determined by the
projection to the original total space; `overTest` supplies the second projection. -/
theorem QuotientObject.Hom.baseChange_ext {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    {P : QuotientObject action T} {Q : QuotientObject action U} (f : U ⟶ T)
    (e l : Q ⟶ P.baseChange f)
    (h : e.iso.iso.hom.left ≫ pullback.fst P.torsor.total.hom f =
      l.iso.iso.hom.left ≫ pullback.fst P.torsor.total.hom f) : e = l := by
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h
  · exact e.overTest.trans l.overTest.symm

/-- The canonical comparison from iterated actual quotient pullback to
direct pullback is a natural isomorphism of the full torsor groupoids. -/
def quotientPullbackComp {S T U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (f : U ⟶ T) (g : V ⟶ U) :
    quotientPullback action f ⋙ quotientPullback action g ≅
      quotientPullback action (g ≫ f) :=
  NatIso.ofComponents (fun P => asIso (quotientPullbackCompComponent P f g)) (by
    intro P Q e
    apply QuotientObject.Hom.baseChange_ext (g ≫ f)
    change ((e.baseChange f).baseChange g).iso.iso.hom.left ≫
        (quotientPullbackCompComponent Q f g).iso.iso.hom.left ≫
          pullback.fst Q.torsor.total.hom (g ≫ f) =
      (quotientPullbackCompComponent P f g).iso.iso.hom.left ≫
        (e.baseChange (g ≫ f)).iso.iso.hom.left ≫
          pullback.fst Q.torsor.total.hom (g ≫ f)
    rw [quotientPullbackCompComponent_fst, QuotientObject.Hom.baseChange_fst]
    have he := (e.baseChange f).baseChange_fst g
    change ((e.baseChange f).baseChange g).iso.iso.hom.left ≫
      pullback.fst (pullback.snd Q.torsor.total.hom f) g =
      pullback.fst (pullback.snd P.torsor.total.hom f) g ≫
        (e.baseChange f).iso.iso.hom.left at he
    rw [← Category.assoc ((e.baseChange f).baseChange g).iso.iso.hom.left,
      he, Category.assoc, QuotientObject.Hom.baseChange_fst]
    rw [← Category.assoc (quotientPullbackCompComponent P f g).iso.iso.hom.left,
      quotientPullbackCompComponent_fst, Category.assoc])

/-- The full quotient arrow remembers its actual total-space map over the
coefficient base; this functor is faithful. -/
def quotientTotal {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) :
    QuotientObject action T ⥤ Over S where
  obj P := P.torsor.totalOverBase
  map e := e.iso.iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Equality of actual total-space maps detects quotient arrows. -/
instance quotientTotal_faithful {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) : (quotientTotal action T).Faithful where
  map_injective h := QuotientObject.Hom.ext _ _ (Iso.ext h)

/-- The total-space map of the inverse quotient arrow is the inverse of
its retained scheme isomorphism. -/
theorem quotientHom_inv_total {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {P Q : QuotientObject action T} (e : P ⟶ Q) :
    (inv e).iso.iso.hom = e.iso.iso.inv := by
  have h : (quotientTotal action T).mapIso (asIso e) = e.iso.iso := Iso.ext rfl
  exact congrArg Iso.inv h

/-- Pullback of quotient arrows commutes with the actual total-space
projection over the coefficient scheme. -/
@[reassoc] theorem QuotientObject.Hom.baseChange_projection {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    {P Q : QuotientObject action T} (e : P ⟶ Q) (f : U ⟶ T) :
    (e.baseChange f).iso.iso.hom ≫ Q.torsor.baseChangeProjection f =
      P.torsor.baseChangeProjection f ≫ e.iso.iso.hom := by
  apply Over.OverMorphism.ext
  exact e.baseChange_fst f

/-- The composition component retains the original total-space projection
as an equation over the coefficient scheme. -/
@[reassoc] theorem quotientPullbackCompComponent_projection {S T U V : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    (P : QuotientObject action T) (f : U ⟶ T) (g : V ⟶ U) :
    (quotientPullbackCompComponent P f g).iso.iso.hom ≫ P.torsor.baseChangeProjection (g ≫ f) =
      (P.torsor.baseChange f).baseChangeProjection g ≫ P.torsor.baseChangeProjection f := by
  apply Over.OverMorphism.ext
  exact quotientPullbackCompComponent_fst P f g

/-- The inverse composition component is characterized by the same
universal projection equation. -/
@[reassoc] theorem quotientPullbackCompComponent_inv_projection {S T U V : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    (P : QuotientObject action T) (f : U ⟶ T) (g : V ⟶ U) :
    (inv (quotientPullbackCompComponent P f g)).iso.iso.hom ≫
      (P.torsor.baseChange f).baseChangeProjection g ≫ P.torsor.baseChangeProjection f =
        P.torsor.baseChangeProjection (g ≫ f) := by
  rw [quotientHom_inv_total, ← quotientPullbackCompComponent_projection,
    Iso.inv_hom_id_assoc]

/-- Equality into an actual quotient pullback may be checked by the
coefficient-base projection; its test projection is already part of each arrow. -/
theorem QuotientObject.Hom.baseChange_ext_projection {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    {P : QuotientObject action T} {Q : QuotientObject action U} (f : U ⟶ T)
    (e l : Q ⟶ P.baseChange f)
    (h : e.iso.iso.hom ≫ P.torsor.baseChangeProjection f =
      l.iso.iso.hom ≫ P.torsor.baseChangeProjection f) : e = l :=
  QuotientObject.Hom.baseChange_ext f e l (congrArg (fun z => z.left) h)

/-- Equality transport of a test map preserves the actual pullback
projection. The equality carries no additional comparison data. -/
@[reassoc] theorem quotientPullback_eqToHom_projection {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    (P : QuotientObject action T) {f g : U ⟶ T} (h : f = g) :
    (eqToHom (congrArg (fun k => P.baseChange k) h)).iso.iso.hom ≫
      P.torsor.baseChangeProjection g = P.torsor.baseChangeProjection f := by
  subst g
  change 𝟙 _ ≫ P.torsor.baseChangeProjection f = _
  exact Category.id_comp _

/-- Abstract diagram calculation for the four comparison arrows in
pullback associativity. All objects remain independent in this calculation. -/
private theorem comparison_chain_projection {𝒞 : Type*} [Category 𝒞]
    {A B C D E F G H I : 𝒞}
    (f₁ : A ⟶ B) (f₂ : B ⟶ C) (f₃ : C ⟶ D) (f₄ : D ⟶ E) (p : E ⟶ F)
    (u : D ⟶ G) (v : G ⟶ F) (w : C ⟶ H) (x : H ⟶ G)
    (y : B ⟶ I) (z : I ⟶ H) (r : I ⟶ F) (s : A ⟶ F)
    (h₄ : f₄ ≫ p = u ≫ v) (h₃ : f₃ ≫ u = w ≫ x)
    (h₂ : f₂ ≫ w = y ≫ z) (h₀ : z ≫ x ≫ v = r) (h₁ : f₁ ≫ y ≫ r = s) :
    f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ p = s := by
  rw [h₄, ← Category.assoc f₃ u v, h₃, Category.assoc w x v,
    ← Category.assoc f₂ w (x ≫ v), h₂, Category.assoc y z (x ≫ v), h₀, h₁]

/-- The native composition projections satisfy associativity on every
quotient torsor; this is the pointwise coherence calculation. -/
private theorem quotientAssociativity_projection {S T U V W : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    (P : QuotientObject action T) (a : U ⟶ T) (b : V ⟶ U) (c : W ⟶ V) :
    (inv (quotientPullbackCompComponent P (b ≫ a) c)).iso.iso.hom ≫
      ((inv (quotientPullbackCompComponent P a b)).baseChange c).iso.iso.hom ≫
      (quotientPullbackCompComponent (P.baseChange a) b c).iso.iso.hom ≫
      (quotientPullbackCompComponent P a (c ≫ b)).iso.iso.hom ≫
        P.torsor.baseChangeProjection ((c ≫ b) ≫ a) =
      (eqToHom (congrArg (fun k => P.baseChange k)
        (Category.assoc c b a).symm)).iso.iso.hom ≫
        P.torsor.baseChangeProjection ((c ≫ b) ≫ a) := by
  rw [quotientPullback_eqToHom_projection P (Category.assoc c b a).symm]
  exact comparison_chain_projection _ _ _ _ _
    ((P.torsor.baseChange a).baseChangeProjection (c ≫ b))
    (P.torsor.baseChangeProjection a)
    (((P.torsor.baseChange a).baseChange b).baseChangeProjection c)
    ((P.torsor.baseChange a).baseChangeProjection b)
    ((P.torsor.baseChange (b ≫ a)).baseChangeProjection c)
    ((inv (quotientPullbackCompComponent P a b)).iso.iso.hom)
    (P.torsor.baseChangeProjection (b ≫ a))
    (P.torsor.baseChangeProjection (c ≫ (b ≫ a)))
    (quotientPullbackCompComponent_projection P a (c ≫ b))
    (quotientPullbackCompComponent_projection (P.baseChange a) b c)
    ((inv (quotientPullbackCompComponent P a b)).baseChange_projection c)
    (quotientPullbackCompComponent_inv_projection P a b)
    (quotientPullbackCompComponent_inv_projection P (b ≫ a) c)

/-- The left identity constraint retains the original total-space
projection after pullback on every quotient torsor. -/
private theorem quotientLeftIdentity_projection {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    (P : QuotientObject action T) (a : U ⟶ T) :
    (inv (quotientPullbackCompComponent P (𝟙 T) a)).iso.iso.hom ≫
      ((quotientPullbackIdComponent P).baseChange a).iso.iso.hom ≫
        P.torsor.baseChangeProjection a =
      (eqToHom (congrArg (fun k => P.baseChange k) (Category.comp_id a))).iso.iso.hom ≫
        P.torsor.baseChangeProjection a := by
  rw [((quotientPullbackIdComponent P).baseChange_projection a)]
  change (inv (quotientPullbackCompComponent P (𝟙 T) a)).iso.iso.hom ≫
    (P.torsor.baseChange (𝟙 T)).baseChangeProjection a ≫
      P.torsor.baseChangeProjection (𝟙 T) = _
  rw [quotientPullbackCompComponent_inv_projection,
    quotientPullback_eqToHom_projection P (Category.comp_id a)]

/-- The right identity constraint is the universal projection equation
of the native identity pullback. -/
private theorem quotientRightIdentity_projection {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} {action : RightSchemeAction G X}
    (P : QuotientObject action T) (a : U ⟶ T) :
    (inv (quotientPullbackCompComponent P a (𝟙 U))).iso.iso.hom ≫
      (P.torsor.baseChange a).baseChangeProjection (𝟙 U) ≫
        P.torsor.baseChangeProjection a =
      (eqToHom (congrArg (fun k => P.baseChange k) (Category.id_comp a))).iso.iso.hom ≫
        P.torsor.baseChangeProjection a := by
  rw [quotientPullbackCompComponent_inv_projection,
    quotientPullback_eqToHom_projection P (Category.id_comp a)]

/-- Internal object assignment used to keep each coherence proof independent. -/
private def quotientPFObj {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}ᵒᵖ) : Cat.{u,u+1} :=
  Cat.of (QuotientObject action T.unop)

/-- Internal morphism assignment for the actual quotient pullback. -/
private def quotientPFMap {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {T U : Scheme.{u}ᵒᵖ} (f : T ⟶ U) :
    quotientPFObj action T ⟶ quotientPFObj action U :=
  (quotientPullback action f.unop).toCatHom

/-- The canonical identity comparison in `Cat`. -/
private def quotientPFId {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}ᵒᵖ) :
    quotientPFMap action (𝟙 T) ≅ 𝟙 (quotientPFObj action T) :=
  Cat.Hom.isoMk (quotientPullbackId action T.unop)

/-- The canonical composition comparison in `Cat`. -/
private def quotientPFComp {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {T U V : Scheme.{u}ᵒᵖ} (f : T ⟶ U) (g : U ⟶ V) :
    quotientPFMap action (f ≫ g) ≅ quotientPFMap action f ≫ quotientPFMap action g :=
  Cat.Hom.isoMk (quotientPullbackComp action f.unop g.unop).symm

/-- Associativity coherence for native quotient pullback in `Cat`. -/
private theorem quotientPF_associativity {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {W X Y Z : Scheme.{u}ᵒᵖ}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (quotientPFComp action (f ≫ g) h).hom ≫
      Bicategory.whiskerRight (quotientPFComp action f g).hom (quotientPFMap action h) ≫
      (Bicategory.associator (quotientPFMap action f) (quotientPFMap action g)
        (quotientPFMap action h)).hom ≫
      Bicategory.whiskerLeft (quotientPFMap action f) (quotientPFComp action g h).inv ≫
      (quotientPFComp action f (g ≫ h)).inv = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext P
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_hom_app, Category.id_comp, Cat.eqToHom_app]
  apply QuotientObject.Hom.baseChange_ext_projection
  change (inv (quotientPullbackCompComponent P (g.unop ≫ f.unop) h.unop)).iso.iso.hom ≫
    ((inv (quotientPullbackCompComponent P f.unop g.unop)).baseChange h.unop).iso.iso.hom ≫
    (quotientPullbackCompComponent (P.baseChange f.unop) g.unop h.unop).iso.iso.hom ≫
    (quotientPullbackCompComponent P f.unop (h.unop ≫ g.unop)).iso.iso.hom ≫
      P.torsor.baseChangeProjection ((h.unop ≫ g.unop) ≫ f.unop) =
    (eqToHom (congrArg (fun k => P.baseChange k)
      (Category.assoc h.unop g.unop f.unop).symm)).iso.iso.hom ≫
      P.torsor.baseChangeProjection ((h.unop ≫ g.unop) ≫ f.unop)
  exact quotientAssociativity_projection P f.unop g.unop h.unop

/-- Left identity coherence for native quotient pullback in `Cat`. -/
private theorem quotientPF_left_unitality {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {T U : Scheme.{u}ᵒᵖ} (f : T ⟶ U) :
    (quotientPFComp action (𝟙 T) f).hom ≫
      Bicategory.whiskerRight (quotientPFId action T).hom (quotientPFMap action f) ≫
      (Bicategory.leftUnitor (quotientPFMap action f)).hom = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext P
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.eqToHom_app]
  apply QuotientObject.Hom.baseChange_ext_projection
  change (inv (quotientPullbackCompComponent P (𝟙 _) f.unop)).iso.iso.hom ≫
    ((quotientPullbackIdComponent P).baseChange f.unop).iso.iso.hom ≫
      P.torsor.baseChangeProjection f.unop =
    (eqToHom (congrArg (fun k => P.baseChange k) (Category.comp_id f.unop))).iso.iso.hom ≫
      P.torsor.baseChangeProjection f.unop
  exact quotientLeftIdentity_projection P f.unop

/-- Right identity coherence for native quotient pullback in `Cat`. -/
private theorem quotientPF_right_unitality {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {T U : Scheme.{u}ᵒᵖ} (f : T ⟶ U) :
    (quotientPFComp action f (𝟙 U)).hom ≫
      Bicategory.whiskerLeft (quotientPFMap action f) (quotientPFId action U).hom ≫
      (Bicategory.rightUnitor (quotientPFMap action f)).hom = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext P
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
    Cat.rightUnitor_hom_app, Cat.eqToHom_app]
  apply QuotientObject.Hom.baseChange_ext_projection
  change (inv (quotientPullbackCompComponent P f.unop (𝟙 _))).iso.iso.hom ≫
    (P.torsor.baseChange f.unop).baseChangeProjection (𝟙 _) ≫
      P.torsor.baseChangeProjection f.unop =
    (eqToHom (congrArg (fun k => P.baseChange k) (Category.id_comp f.unop))).iso.iso.hom ≫
      P.torsor.baseChangeProjection f.unop
  exact quotientRightIdentity_projection P f.unop

/-- Pullback of actual torsors and equivariant maps, with canonical
identity, composition, and coherence, gives the all-scheme quotient pseudofunctor. -/
def quotientPseudofunctor {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) : SchemePF.{u} :=
  LocallyDiscrete.mkPseudofunctor (quotientPFObj action) (quotientPFMap action)
    (quotientPFId action) (quotientPFComp action)
    (quotientPF_associativity action) (quotientPF_left_unitality action)
    (quotientPF_right_unitality action)

/-- The quotient fiber is precisely the actual equivariant torsor groupoid
used to construct the pseudofunctor, on every test scheme. -/
def quotientFiber {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) :
    Fiber (quotientPseudofunctor action) T ≌ QuotientObject action T :=
  CategoryTheory.Equivalence.refl

/-- The quotient construction has groupoid fibers through its actual
fiber comparison with all equivariant torsor isomorphisms. -/
theorem quotientPseudofunctor_isGroupoid {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) :
    IsGroupoid (Fiber (quotientPseudofunctor action) T) :=
  isGroupoid_of_reflects_iso (quotientFiber action T).functor

/-- Parallel arrows into the represented coefficient base are unique. -/
private theorem quotientBase_hom_ext {S T : Scheme.{u}}
    {a b : Fiber (representedScheme S) T} (f g : a ⟶ b) : f = g :=
  @Subsingleton.elim (a.down ⟶ b.down) inferInstance f g

/-- Reading the quotient torsor's structural base map is a functor on
its full groupoid, including each actual equivariant isomorphism. -/
private def quotientBaseFunctor {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) :
    QuotientObject action T ⥤ Fiber (representedScheme S) T where
  obj P := ⟨⟨P.base⟩⟩
  map e := eqToHom (by
    apply ULift.ext
    apply Discrete.ext
    exact e.base_eq)
  map_id _ := quotientBase_hom_ext _ _
  map_comp _ _ := quotientBase_hom_ext _ _

/-- Two natural transformations to a represented fiber agree by uniqueness of each arrow. -/
private theorem representedTwoCell_ext {S : Scheme.{u}} {C : Cat.{u,u+1}}
    {a : LocallyDiscrete (Scheme.{u})ᵒᵖ} {F G : C ⟶ (representedScheme S).obj a}
    (f g : F ⟶ G) : f = g := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext P
  exact quotientBase_hom_ext _ _

/-- Fiberwise functors and naturality isomorphisms into a represented scheme supply all
three coherence equations by discreteness of its fibers. -/
private def strongTransToRepresented {F : SchemePF.{u}} (S : Scheme.{u})
    (app : ∀ a, F.obj a ⟶ (representedScheme S).obj a)
    (nat : ∀ {a b} (g : a ⟶ b), F.map g ≫ app b ≅ app a ≫ (representedScheme S).map g) :
    F.StrongTrans (representedScheme S) where
  app := app
  naturality := nat
  naturality_naturality _ := representedTwoCell_ext _ _
  naturality_id _ := representedTwoCell_ext _ _
  naturality_comp _ _ := representedTwoCell_ext _ _

/-- The quotient's actual map to its original coefficient scheme reads
the structural base map, naturally on all test schemes and pullbacks. -/
def quotientBase {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) :
    (quotientPseudofunctor action).StrongTrans (representedScheme S) :=
  strongTransToRepresented S (fun a => (quotientBaseFunctor action a.as.unop).toCatHom)
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun P => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      rfl)) (by
        intros
        exact quotientBase_hom_ext _ _)))

end
end SHIGURE.StackGeometry
