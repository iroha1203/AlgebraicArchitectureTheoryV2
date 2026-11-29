import Formal.SHIGURE.Part2.Quotient.RealizationFrameFunctor
import Formal.SHIGURE.Part2.Quotient.QuotientPullbackFunctor

/-! # Actual regular charts for quotient objects

The regular right torsor and its native orbit map give quotient objects
from actual coefficient points. Original local torsor trivializations
supply local lifts to these charts; no global carrier frame is assumed.

## Implementation notes
Native slice pullback comparisons retain their group comparisons. Action
and coefficient identities are proved on arbitrary actual test points.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

/-- The native identity comparison on schemes compares the pulled-back
action with its original action restricted by the native group comparison. -/
def RightSchemeAction.baseChangeId {S : Scheme.{u}} {G : Grp (Over S)}
    {X : Over S} (a : RightSchemeAction G X) :
    EquivariantIso (a.baseChange (𝟙 S)) (a.restrict (groupBaseChangeId G).hom) where
  iso := (Over.pullbackId (X := S)).app X
  equivariant := by
    change ((Over.pullbackId (X := S)).hom.app X ⊗ₘ 𝟙 _) ≫
      (𝟙 _ ⊗ₘ ((Over.pullbackId (X := S)).hom.app G.X ≫ 𝟙 _)) ≫ a.action =
      (Functor.LaxMonoidal.μ (Over.pullback (𝟙 S)) X G.X ≫
        (Over.pullback (𝟙 S)).map a.action) ≫ (Over.pullbackId (X := S)).hom.app X
    rw [Category.comp_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    change (((Over.pullbackId (X := S)).hom.app X) ⊗ₘ
      ((Over.pullbackId (X := S)).hom.app G.X)) ≫
      Functor.LaxMonoidal.μ (𝟭 (Over S)) X G.X ≫ (𝟭 (Over S)).map a.action = _
    rw [← NatTrans.IsMonoidal.tensor_assoc, ← NatTrans.naturality, Category.assoc]

/-- Actual slice pullback takes the regular action to the regular action
of its actual native pulled-back group. -/
def regularActionBaseChangeIso {S T : Scheme.{u}} (G : Grp (Over S)) (f : T ⟶ S) :
    EquivariantIso ((regularAction G).baseChange f) (regularAction (groupBaseChange G f)) where
  iso := Iso.refl _
  equivariant := by
    simp only [Iso.refl_hom, id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl

/-- The actual pulled-back group is a right torsor under itself. The
identity fppf cover and native regular pullback comparison trivialize it. -/
def regularRightTorsor {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S) :
    RightTorsor G (Over.mk b) where
  total := (groupBaseChange G b).X
  action := regularAction (groupBaseChange G b)
  locallyTrivial := by
    let C : SchemeDescent.FppfCover.{u,u} T :=
      Scheme.Cover.mkOfCovers PUnit (fun _ => T) (fun _ => 𝟙 T)
        (fun x => ⟨PUnit.unit, x, rfl⟩) (fun _ => ⟨inferInstance, inferInstance⟩)
    exact ⟨C, fun i => ⟨regularActionBaseChangeIso (groupBaseChange G b) (C.f i)⟩⟩

/-- The regular torsor has the actual native pulled-back group as total space. -/
@[simp] theorem regularRightTorsor_total {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S) :
    (regularRightTorsor G b).total = (groupBaseChange G b).X := rfl

/-- The actual projection of the regular torsor to its original group. -/
def regularGroupProjection {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S) :
    (regularRightTorsor G b).totalOverBase ⟶ G.X :=
  Over.homMk (pullback.fst G.X.hom b) (by
    change pullback.fst G.X.hom b ≫ G.X.hom = pullback.snd G.X.hom b ≫ b
    exact pullback.condition)

/-- The actual regular total projection to its original test scheme. -/
def regularBaseProjection {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S) :
    (regularRightTorsor G b).totalOverBase ⟶ Over.mk b :=
  Over.homMk (pullback.snd G.X.hom b) rfl

/-- The native orbit map from the actual regular torsor, for an actual
coefficient-base point in the acted-on scheme. -/
def regularOrbitMap {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) {b : T ⟶ S} (x : Over.mk b ⟶ X) :
    (regularRightTorsor G b).totalOverBase ⟶ X :=
  CartesianMonoidalCategory.lift (regularBaseProjection G b ≫ x)
    (regularGroupProjection G b) ≫ a.action

/-- The coefficient-base point induced on a further actual test scheme. -/
private def orbitBasePoint {S T : Scheme.{u}} {X : Over S} {b : T ⟶ S}
    (x : Over.mk b ⟶ X) (U : Over T) : (Over.map b).obj U ⟶ X :=
  (Over.homMk U.hom rfl : (Over.map b).obj U ⟶ Over.mk b) ≫ x

/-- Every actual regular-torsor point is sent to its original orbit value. -/
theorem regularOrbitMap_points {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) {b : T ⟶ S} (x : Over.mk b ⟶ X)
    (U : Over T) (g : U ⟶ (groupBaseChange G b).X) :
    (Over.map b).map g ≫ regularOrbitMap a x =
      CartesianMonoidalCategory.lift (orbitBasePoint x U) (groupBaseChangePoints G b U g) ≫
        a.action := by
  unfold regularOrbitMap
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst]
    apply Over.OverMorphism.ext
    change g.left ≫ (pullback.snd G.X.hom b ≫ x.left) = U.hom ≫ x.left
    rw [← Category.assoc]
    exact congrArg (fun f => f ≫ x.left) g.w
  · simp only [CartesianMonoidalCategory.lift_snd]
    apply Over.OverMorphism.ext
    rfl

/-- Pointwise multiplication of an action, proved before scheme specialization. -/
private theorem chartAction_mul {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (M Z : C) [MonObj M] (a : Z ⊗ M ⟶ Z)
    (assoc : (α_ Z M M).hom ≫ (𝟙 Z ⊗ₘ MonObj.mul) ≫ a =
      (a ⊗ₘ 𝟙 M) ≫ a) {U : C} (x : U ⟶ Z) (g h : U ⟶ M) :
    CartesianMonoidalCategory.lift x (g * h) ≫ a =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x g ≫ a) h ≫ a := by
  have h := congrArg (fun z => CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift x g) h ≫ z) assoc
  simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc,
    CartesianMonoidalCategory.lift_lift_associator_hom_assoc, Category.comp_id,
    Hom.mul_def] using h

/-- Native equivariance can be checked on all actual tests over the intermediate base. -/
private theorem orbit_equivariant_from_points {S T : Scheme.{u}} (b : T ⟶ S)
    (G : Grp (Over S)) (P : Over T) (a : RightSchemeAction (groupBaseChange G b) P)
    (X : Over S) (c : RightSchemeAction G X) (m : (Over.map b).obj P ⟶ X)
    (test : ∀ (U : Over T) (x : U ⟶ P) (g : U ⟶ (groupBaseChange G b).X),
      CartesianMonoidalCategory.lift ((Over.map b).map x ≫ m) (groupBaseChangePoints G b U g) ≫
        c.action = (Over.map b).map (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ m) :
    (m ⊗ₘ 𝟙 G.X) ≫ c.action = (actionOverOriginalBase b G P a).action ≫ m := by
  let R := (Over.map b).obj P
  let Z := R ⊗ G.X
  let p := CartesianMonoidalCategory.fst R G.X
  let q := CartesianMonoidalCategory.snd R G.X
  let U : Over T := Over.mk (p.left ≫ P.hom)
  let x : U ⟶ P := Over.homMk p.left rfl
  let q' : (Over.map b).obj U ⟶ G.X := Over.homMk q.left (by
    change q.left ≫ G.X.hom = (p.left ≫ P.hom) ≫ b
    exact q.w.trans (p.w.symm.trans (Category.assoc p.left P.hom b).symm))
  let g := (groupBaseChangePoints G b U).symm q'
  let t := CartesianMonoidalCategory.lift ((Over.map b).map x) (groupBaseChangePoints G b U g)
  have ht : t.left = 𝟙 Z.left := by
    dsimp only [t, g]
    rw [Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · simp only [Over.lift_left, pullback.lift_fst]
      rfl
    · simp only [Over.lift_left, pullback.lift_snd]
      rfl
  haveI : IsIso (t.left : Z.left ⟶ Z.left) := by
    rw [ht]
    exact inferInstanceAs (IsIso (𝟙 Z.left : Z.left ⟶ Z.left))
  haveI : IsIso ((Over.forget S).map t) := inferInstanceAs (IsIso (t.left : Z.left ⟶ Z.left))
  haveI : IsIso t := isIso_of_reflects_iso t (Over.forget S)
  apply (cancel_epi t).mp
  calc
    _ = CartesianMonoidalCategory.lift ((Over.map b).map x ≫ m) (groupBaseChangePoints G b U g) ≫
        c.action := by
      change (CartesianMonoidalCategory.lift _ _ ≫ (m ⊗ₘ 𝟙 G.X) ≫ c.action) = _
      rw [CartesianMonoidalCategory.lift_map_assoc, Category.comp_id]
    _ = (Over.map b).map (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ m := test U x g
    _ = _ := by
      rw [← Category.assoc]
      exact congrArg (fun q => q ≫ m) (actionOverOriginalBase_points b G P a U x g).symm

/-- The actual regular orbit map is equivariant for the original native group. -/
theorem regularOrbitMap_equivariant {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) {b : T ⟶ S} (x : Over.mk b ⟶ X) :
    (regularOrbitMap a x ⊗ₘ 𝟙 G.X) ≫ a.action =
      (regularRightTorsor G b).actionOverBase.action ≫ regularOrbitMap a x := by
  rw [RightTorsor.actionOverBase_action]
  apply orbit_equivariant_from_points b G (groupBaseChange G b).X
    (regularAction (groupBaseChange G b)) X a (regularOrbitMap a x)
  intro U g h
  rw [regularOrbitMap_points, regularOrbitMap_points]
  have hm := (groupBaseChangePointsMulEquiv G b U).map_mul g h
  change groupBaseChangePoints G b U
    (CartesianMonoidalCategory.lift g h ≫ MonObj.mul) =
      groupBaseChangePoints G b U g * groupBaseChangePoints G b U h at hm
  change _ = CartesianMonoidalCategory.lift (orbitBasePoint x U)
    (groupBaseChangePoints G b U (CartesianMonoidalCategory.lift g h ≫ MonObj.mul)) ≫ a.action
  rw [hm]
  exact (chartAction_mul G.X X a.action a.assoc (orbitBasePoint x U)
    (groupBaseChangePoints G b U g) (groupBaseChangePoints G b U h)).symm

/-- An actual coefficient point gives its actual regular quotient object. -/
def regularQuotientObject {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) {b : T ⟶ S} (x : Over.mk b ⟶ X) : QuotientObject a T where
  base := b
  torsor := regularRightTorsor G b
  map := regularOrbitMap a x
  equivariant := regularOrbitMap_equivariant a x

/-- The quotient atlas uses the actual regular orbit object at the identity point. -/
def quotientAtlas {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) :
    (representedScheme X.left).StrongTrans (quotientPseudofunctor a) :=
  schemePoint _ (regularQuotientObject a (𝟙 X))

/-- The actual native group unit is a section of the regular total over
its original coefficient base. -/
def regularUnitSection {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S) :
    Over.mk b ⟶ (regularRightTorsor G b).totalOverBase :=
  Over.homMk (MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G b).X).left (by
    have hw := (MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G b).X).w
    change (MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G b).X).left ≫
      (groupBaseChange G b).X.hom = 𝟙 T at hw
    change (MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G b).X).left ≫
      ((groupBaseChange G b).X.hom ≫ b) = b
    rw [← Category.assoc, hw]
    exact Category.id_comp b)

/-- Original native equivariance evaluates to native test-base action values. -/
private theorem original_equivariant_points {S T : Scheme.{u}} (b : T ⟶ S)
    (G : Grp (Over S)) (P : Over T) (a : RightSchemeAction (groupBaseChange G b) P)
    {X : Over S} (c : RightSchemeAction G X) (m : (Over.map b).obj P ⟶ X)
    (equivariant : (m ⊗ₘ 𝟙 G.X) ≫ c.action = (actionOverOriginalBase b G P a).action ≫ m)
    (U : Over T) (x : U ⟶ P) (g : U ⟶ (groupBaseChange G b).X) :
    CartesianMonoidalCategory.lift ((Over.map b).map x ≫ m) (groupBaseChangePoints G b U g) ≫
      c.action = (Over.map b).map (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ m := by
  calc
    _ = CartesianMonoidalCategory.lift ((Over.map b).map x) (groupBaseChangePoints G b U g) ≫
        ((m ⊗ₘ 𝟙 G.X) ≫ c.action) := by
      rw [CartesianMonoidalCategory.lift_map_assoc, Category.comp_id]
    _ = CartesianMonoidalCategory.lift ((Over.map b).map x) (groupBaseChangePoints G b U g) ≫
        ((actionOverOriginalBase b G P a).action ≫ m) :=
      congrArg (fun z => CartesianMonoidalCategory.lift ((Over.map b).map x)
        (groupBaseChangePoints G b U g) ≫ z) equivariant
    _ = _ := by rw [← Category.assoc, actionOverOriginalBase_points]

/-- A native equivariant map out of the regular torsor is exactly the
orbit map of its actual unit value. -/
theorem regularEquivariantMap_eq_orbit {S T : Scheme.{u}} {G : Grp (Over S)}
    {X : Over S} (a : RightSchemeAction G X) (b : T ⟶ S)
    (m : (regularRightTorsor G b).totalOverBase ⟶ X)
    (equivariant : (m ⊗ₘ 𝟙 G.X) ≫ a.action =
      (regularRightTorsor G b).actionOverBase.action ≫ m) :
    m = regularOrbitMap a (regularUnitSection G b ≫ m) := by
  rw [RightTorsor.actionOverBase_action] at equivariant
  let U := (groupBaseChange G b).X
  have h := original_equivariant_points b G U (regularAction (groupBaseChange G b))
    a m equivariant U (1 : U ⟶ U) (𝟙 U)
  have hm : CartesianMonoidalCategory.lift (1 : U ⟶ U) (𝟙 U) ≫
      (regularAction (groupBaseChange G b)).action = 𝟙 U := by
    change (1 : U ⟶ U) * (𝟙 U) = 𝟙 U
    exact one_mul _
  rw [hm, CategoryTheory.Functor.map_id, Category.id_comp] at h
  have hu : (Over.map b).map (1 : U ⟶ U) ≫ m =
      orbitBasePoint (regularUnitSection G b ≫ m) U := by
    apply Over.OverMorphism.ext
    change (U.hom ≫ (MonObj.one : 𝟙_ (Over T) ⟶ U).left) ≫ m.left =
      U.hom ≫ ((MonObj.one : 𝟙_ (Over T) ⟶ U).left ≫ m.left)
    exact Category.assoc _ _ _
  rw [hu] at h
  have horbit := regularOrbitMap_points a (regularUnitSection G b ≫ m) U (𝟙 U)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at horbit
  exact (horbit.trans h).symm

/-- A native torsor trivialization retains its actual scheme isomorphism
when viewed over the original coefficient base. -/
private def trivializationOverBase {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {a : RightSchemeAction G X} (P : QuotientObject a T)
    (e : RightTorsor.Iso P.torsor (regularRightTorsor G P.base)) :
    EquivariantIso (regularRightTorsor G P.base).actionOverBase P.torsor.actionOverBase := by
  unfold RightTorsor.actionOverBase
  exact EquivariantIso.overOriginalBase P.base G e.symm

/-- The original quotient coefficient point obtained from a native
local trivialization, by evaluating its actual inverse at the native group unit. -/
def trivializedQuotientPoint {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {a : RightSchemeAction G X} (P : QuotientObject a T)
    (e : RightTorsor.Iso P.torsor (regularRightTorsor G P.base)) : Over.mk P.base ⟶ X :=
  regularUnitSection G P.base ≫ (trivializationOverBase P e).iso.hom ≫ P.map

/-- A native torsor trivialization identifies the actual original
quotient object with the regular orbit quotient of its actual unit value. -/
def trivializedQuotientIso {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {a : RightSchemeAction G X} (P : QuotientObject a T)
    (e : RightTorsor.Iso P.torsor (regularRightTorsor G P.base)) :
    regularQuotientObject a (trivializedQuotientPoint P e) ≅ P := by
  let eo := trivializationOverBase P e
  let m := eo.iso.hom ≫ P.map
  have hm : (m ⊗ₘ 𝟙 G.X) ≫ a.action =
      (regularRightTorsor G P.base).actionOverBase.action ≫ m := by
    change ((eo.iso.hom ≫ P.map) ⊗ₘ 𝟙 G.X) ≫ a.action = _
    rw [← Category.id_comp (𝟙 G.X), ← tensorHom_comp_tensorHom,
      Category.assoc, P.equivariant, ← Category.assoc, eo.equivariant, Category.assoc]
  have hp := regularEquivariantMap_eq_orbit a P.base m hm
  let f : regularQuotientObject a (trivializedQuotientPoint P e) ⟶ P := {
    base_eq := rfl
    iso := eo
    overTest := e.iso.inv.w
    preservesMap := by
      change m = regularOrbitMap a (trivializedQuotientPoint P e)
      simpa only [trivializedQuotientPoint, m, eo, Category.assoc] using hp }
  exact asIso (C := QuotientObject a T) f

/-- The original local torsor trivialization is normalized through the
native group pullback comparison, retaining the original covering map. -/
def localRegularTorsorIso {S T U : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {a : RightSchemeAction G X} (P : QuotientObject a T) (f : U ⟶ T)
    (e : EquivariantIso (P.torsor.action.baseChange f)
      (regularAction (groupBaseChange (groupBaseChange G P.base) f))) :
    RightTorsor.Iso (P.baseChange f).torsor (regularRightTorsor G (f ≫ P.base)) :=
  (e.restrict (groupBaseChangeComp G P.base f).hom).trans
    (regularActionIso (groupBaseChangeComp G P.base f)).symm

/-- An actual section over the test scheme, regarded over the original coefficient base. -/
def sectionOverBase {S T : Scheme.{u}} (b : T ⟶ S) (P : Over T)
    (p : 𝟙_ (Over T) ⟶ P) : Over.mk b ⟶ (Over.map b).obj P :=
  Over.homMk p.left (by
    have hp : p.left ≫ P.hom = 𝟙 T := p.w
    change p.left ≫ (P.hom ≫ b) = b
    rw [← Category.assoc, hp]
    exact Category.id_comp b)

/-- A native trivialization sending a specified section to the group unit
has precisely that section's original coefficient point. -/
theorem trivializedQuotientPoint_section {S T : Scheme.{u}} {G : Grp (Over S)}
    {X : Over S} {a : RightSchemeAction G X} (P : QuotientObject a T)
    (e : RightTorsor.Iso P.torsor (regularRightTorsor G P.base))
    (p : 𝟙_ (Over T) ⟶ P.torsor.total)
    (unit : p ≫ e.iso.hom = (MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G P.base).X)) :
    trivializedQuotientPoint P e = sectionOverBase P.base P.torsor.total p ≫ P.map := by
  have hp := congrArg (fun q => q ≫ e.iso.inv) unit
  change (p ≫ e.iso.hom) ≫ e.iso.inv =
    (MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G P.base).X) ≫ e.iso.inv at hp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hp
  have hs : regularUnitSection G P.base ≫ (trivializationOverBase P e).iso.hom =
      sectionOverBase P.base P.torsor.total p := by
    apply Over.OverMorphism.ext
    exact (congrArg (fun q => q.left) hp).symm
  unfold trivializedQuotientPoint
  rw [← Category.assoc, hs]

end
end SHIGURE.StackGeometry

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- Natural bijections on actual test morphisms construct their actual
representing scheme isomorphism by its two universal points. -/
private def chartIsoOfPointEquiv {C : Type*} [Category C] {A B : C}
    (e : ∀ U : C, (U ⟶ A) ≃ (U ⟶ B))
    (natural : ∀ {U V : C} (f : V ⟶ U) (x : U ⟶ A), e V (f ≫ x) = f ≫ e U x) :
    A ≅ B where
  hom := e A (𝟙 A)
  inv := (e B).symm (𝟙 B)
  hom_inv_id := by
    apply (e A).injective
    rw [natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    have h := natural ((e B).symm (𝟙 B)) (𝟙 A)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

/-- The constructed representing isomorphism evaluates to the supplied
actual point bijection on every test scheme. -/
private theorem chartIsoOfPointEquiv_points {C : Type*} [Category C] {A B : C}
    (e : ∀ U : C, (U ⟶ A) ≃ (U ⟶ B))
    (natural : ∀ {U V : C} (f : V ⟶ U) (x : U ⟶ A), e V (f ≫ x) = f ≫ e U x)
    (U : C) (x : U ⟶ A) :
    x ≫ (chartIsoOfPointEquiv e natural).hom = e U x := by
  simpa only [Category.comp_id] using (natural x (𝟙 A)).symm

/-- The original selected global frame, restricted to an arbitrary actual test scheme. -/
private def chartReferenceFrames {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b)
    (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) (U : Over T) : Frames P rank E U.hom :=
  framePointOverEquiv P rank E U (CartesianMonoidalCategory.toUnit U ≫ p)

/-- The restricted selected frame uses exactly the frame sheaf's actual restriction. -/
private theorem chartReferenceFrames_natural {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) {U V : Over T} (f : V ⟶ U) :
    chartReferenceFrames P rank E p V =
      fun s => pullFrames P rank E U.hom f.left (chartReferenceFrames P rank E p U) s ≪≫
        (Scheme.Modules.pullbackCongr f.w).app (E.obj.carrier s) := by
  unfold chartReferenceFrames
  rw [← CartesianMonoidalCategory.comp_toUnit f, Category.assoc]
  exact framePointOverEquiv_natural P rank E f _

/-- Relative to its original selected global frame, every actual frame
point has precisely one native frame-group point. -/
private def chartFramePointEquiv {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b)
    (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) (U : Over T) :
    (U ⟶ frameScheme P rank E) ≃
      (U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) :=
  (framePointOverEquiv P rank E U).trans
    ((frameCoordinates P rank E U.hom (chartReferenceFrames P rank E p U)).trans
      (frameGroupBaseChangePointsMulEquiv rank b U).symm.toEquiv)

/-- The point coordinates recover the actual matrices of the original frame. -/
private theorem chartFramePointEquiv_read {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) (U : Over T)
    (x : U ⟶ frameScheme P rank E) :
    frameGroupBaseChangePointsMulEquiv rank b U (chartFramePointEquiv P rank E p U x) =
      frameCoordinates P rank E U.hom (chartReferenceFrames P rank E p U)
        (framePointOverEquiv P rank E U x) := by
  exact (frameGroupBaseChangePointsMulEquiv rank b U).apply_symm_apply _

/-- These actual frame-coordinate bijections commute with every test morphism. -/
private theorem chartFramePointEquiv_natural {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) {U V : Over T}
    (f : V ⟶ U) (x : U ⟶ frameScheme P rank E) :
    chartFramePointEquiv P rank E p V (f ≫ x) = f ≫ chartFramePointEquiv P rank E p U x := by
  apply (frameGroupBaseChangePointsMulEquiv rank b V).injective
  rw [chartFramePointEquiv_read]
  funext s
  rw [frameGroupBaseChangePoints_natural, chartFramePointEquiv_read,
    chartReferenceFrames_natural P rank E p f, framePointOverEquiv_natural]
  exact frameCoordinates_pullback P rank E f
    (framePointOverEquiv P rank E U x) (chartReferenceFrames P rank E p U) s

/-- One selected actual global frame identifies the actual frame scheme
with the native frame-group scheme over its original test scheme. -/
def frameGlobalSchemeIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) :
    frameScheme P rank E ≅
      (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X :=
  chartIsoOfPointEquiv (chartFramePointEquiv P rank E p)
    (chartFramePointEquiv_natural P rank E p)

/-- This scheme isomorphism reads exactly the original actual frame coordinates. -/
theorem frameGlobalSchemeIso_points {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) (U : Over T)
    (x : U ⟶ frameScheme P rank E) :
    frameGroupBaseChangePointsMulEquiv rank b U (x ≫ (frameGlobalSchemeIso P rank E p).hom) =
      frameCoordinates P rank E U.hom (chartReferenceFrames P rank E p U)
        (framePointOverEquiv P rank E U x) := by
  have h : x ≫ (frameGlobalSchemeIso P rank E p).hom = chartFramePointEquiv P rank E p U x :=
    chartIsoOfPointEquiv_points (chartFramePointEquiv P rank E p)
      (chartFramePointEquiv_natural P rank E p) U x
  rw [h]
  exact chartFramePointEquiv_read P rank E p U x

omit [Finite sig.SortType] in
/-- Right precomposition multiplies the original frame-coordinate matrices on the right. -/
private theorem chartFrameCoordinates_act {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (c a : Frames P rank E f)
    (g : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U, ⊤)) :
    frameCoordinates P rank E f c (actFrames P rank E f a g) =
      frameCoordinates P rank E f c a * g := by
  have ha : actFrames P rank E f c (frameCoordinates P rank E f c a) = a :=
    (frameCoordinates P rank E f c).injective (frameCoordinates_actFrames P rank E f c _)
  calc
    _ = frameCoordinates P rank E f c
        (actFrames P rank E f (actFrames P rank E f c (frameCoordinates P rank E f c a)) g) :=
      congrArg (fun z => frameCoordinates P rank E f c (actFrames P rank E f z g)) ha.symm
    _ = frameCoordinates P rank E f c
        (actFrames P rank E f c (frameCoordinates P rank E f c a * g)) := by rw [actFrames_mul]
    _ = _ := frameCoordinates_actFrames P rank E f c _

/-- A pointwise equivariance equation is the actual native action diagram. -/
private theorem chart_equivariant_of_points {S : Scheme.{u}} {G : Grp (Over S)}
    {X Y : Over S} (a : RightSchemeAction G X) (c : RightSchemeAction G Y) (i : X ≅ Y)
    (test : ∀ (U : Over S) (x : U ⟶ X) (g : U ⟶ G.X),
      CartesianMonoidalCategory.lift (x ≫ i.hom) g ≫ c.action =
        (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ i.hom) :
    (i.hom ⊗ₘ 𝟙 G.X) ≫ c.action = a.action ≫ i.hom := by
  have hp : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst X G.X ≫ i.hom)
      (CartesianMonoidalCategory.snd X G.X) = i.hom ⊗ₘ 𝟙 G.X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.tensorHom_fst]
    · simp only [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_snd,
        Category.comp_id]
  have h := test (X ⊗ G.X) (CartesianMonoidalCategory.fst X G.X)
    (CartesianMonoidalCategory.snd X G.X)
  rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp, hp] at h
  exact h

/-- The selected-frame coordinate isomorphism is equivariant for the
actual native frame action and the actual regular right action. -/
def frameGlobalEquivariantIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) :
    EquivariantIso (frameAction P rank E)
      (regularAction (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b)) where
  iso := frameGlobalSchemeIso P rank E p
  equivariant := by
    apply chart_equivariant_of_points
    intro U x g
    apply (frameGroupBaseChangePointsMulEquiv rank b U).injective
    change frameGroupBaseChangePointsMulEquiv rank b U
      ((x ≫ (frameGlobalSchemeIso P rank E p).hom) * g) = _
    rw [map_mul, frameGlobalSchemeIso_points, frameGlobalSchemeIso_points,
      frameAction_points, framePointAction_frames, chartFrameCoordinates_act]

omit [Finite sig.SortType] in
/-- Coordinates of an actual frame relative to itself are the native identity matrices. -/
private theorem chartFrameCoordinates_self {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (a : Frames P rank E f) : frameCoordinates P rank E f a a = 1 := by
  have h := frameCoordinates_actFrames P rank E f a 1
  rw [actFrames_one] at h
  exact h

/-- The original chosen global frame is sent to the actual native group unit. -/
theorem frameGlobalEquivariantIso_unit {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (p : 𝟙_ (Over T) ⟶ frameScheme P rank E) :
    p ≫ (frameGlobalEquivariantIso P rank E p).iso.hom =
      (MonObj.one : 𝟙_ (Over T) ⟶
        (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) := by
  apply (frameGroupBaseChangePointsMulEquiv rank b (𝟙_ (Over T))).injective
  change frameGroupBaseChangePointsMulEquiv rank b (𝟙_ (Over T))
    (p ≫ (frameGlobalSchemeIso P rank E p).hom) = _
  rw [frameGlobalSchemeIso_points]
  have href : chartReferenceFrames P rank E p (𝟙_ (Over T)) =
      framePointOverEquiv P rank E (𝟙_ (Over T)) p := by
    unfold chartReferenceFrames
    rw [CartesianMonoidalCategory.toUnit_unit, Category.id_comp]
  rw [href, chartFrameCoordinates_self]
  have h := (frameGroupBaseChangePointsMulEquiv rank b (𝟙_ (Over T))).map_one
  simpa only [Hom.one_def, CartesianMonoidalCategory.toUnit_unit, Category.id_comp] using h.symm

/-- The universal equal-rank marking gives genuine bases on the actual universal realization. -/
def universalBasedRealization : Marked.SchemeBasedRealization P rank (basedSchemeBase P rank) where
  realization := basedUniversal P rank
  basis s := by
    letI := basedUniversal_basis P rank s
    exact asIso ((Marked.universalMarked P rank rank).obj.marking s)

/-- Turning the actual universal bases back into markings retains the original universal family. -/
private theorem universalBasedRealization_marked :
    basedMarkedRealization P rank (universalBasedRealization P rank) =
      Marked.universalMarked P rank rank := by
  apply ObjectProperty.FullSubcategory.ext
  rfl

/-- The actual universal based realization has the identity coefficient point. -/
theorem universalBasedRealization_point :
    basedPoint P rank (universalBasedRealization P rank) = 𝟙 (Over.mk (basedSchemeBase P rank)) := by
  unfold basedPoint
  apply (Marked.markedSchemePointEquiv P rank rank _ _).injective
  rw [Equiv.apply_symm_apply]
  change Marked.markClass P rank rank
      (basedMarkedRealization P rank (universalBasedRealization P rank)) =
    Marked.relativeMarkPullback P rank rank
      (Marked.markClass P rank rank (Marked.universalMarked P rank rank)) (𝟙 _)
  rw [universalBasedRealization_marked, Marked.relativeMarkPullback_id]

/-- An actual coefficient point pulls back the actual universal family
and its actual bases, retaining its written coefficient-base equality. -/
def basedRealizationOfPoint {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (x : Over.mk b ⟶ Over.mk (basedSchemeBase P rank)) : Marked.SchemeBasedRealization P rank b :=
  basedRealizationBaseCongr P rank x.w
    (basedRealizationPullback P rank (universalBasedRealization P rank) x.left)

/-- The local realization retains precisely the actual primitive structure
of the universal family pulled back along its original coefficient point. -/
theorem basedRealizationOfPoint_obj {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (x : Over.mk b ⟶ Over.mk (basedSchemeBase P rank)) :
    (basedRealizationOfPoint P rank x).realization.obj =
      ((schemeRealizationPullback P rank (basedSchemeBase P rank) x.left).obj
        (basedUniversal P rank)).obj := rfl

/-- The actual based universal pullback has exactly the original coefficient point. -/
theorem basedRealizationOfPoint_point {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (x : Over.mk b ⟶ Over.mk (basedSchemeBase P rank)) :
    basedPoint P rank (basedRealizationOfPoint P rank x) = x := by
  apply Over.OverMorphism.ext
  unfold basedRealizationOfPoint
  rw [basedPoint_baseCongr]
  have h := congrArg (fun f => f.left)
    (basedPoint_pullback P rank (universalBasedRealization P rank) x.left)
  rw [universalBasedRealization_point, Category.comp_id] at h
  exact h.symm

/-- The actual identity pullback of a based realization supplies a
global point of its actual frame scheme. -/
def basedFrameSection {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (B : Marked.SchemeBasedRealization P rank b) :
    𝟙_ (Over T) ⟶ frameScheme P rank B.realization :=
  (framePointOverEquiv P rank B.realization (Over.mk (𝟙 T))).symm
    (basedRealizationPullback P rank B (𝟙 T)).basis

/-- At this original selected frame, the coefficient map is exactly the
original based coefficient point. Only actual pullback naturality is used. -/
theorem basedFrameSection_coefficient {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (B : Marked.SchemeBasedRealization P rank b) :
    sectionOverBase b (frameTorsor P rank B.realization).total (basedFrameSection P rank B) ≫
      frameCoefficientMap P rank B.realization = basedPoint P rank B := by
  apply Over.OverMorphism.ext
  have hp : framePointOverEquiv P rank B.realization (Over.mk (𝟙 T))
      (basedFrameSection P rank B) = (basedRealizationPullback P rank B (𝟙 T)).basis :=
    (framePointOverEquiv P rank B.realization (Over.mk (𝟙 T))).apply_symm_apply _
  have h := frameCoefficientMap_points P rank B.realization (Over.mk (𝟙 T))
    (basedFrameSection P rank B)
  rw [hp] at h
  change (basedFrameSection P rank B).left ≫ (frameCoefficientMap P rank B.realization).left =
    (basedPoint P rank (basedRealizationPullback P rank B (𝟙 T))).left at h
  have hu := congrArg (fun f => f.left) (basedPoint_pullback P rank B (𝟙 T))
  change (𝟙 T) ≫ (basedPoint P rank B).left =
    (basedPoint P rank (basedRealizationPullback P rank B (𝟙 T))).left at hu
  rw [Category.id_comp] at hu
  exact h.trans hu.symm

/-- The actual frame quotient of a based realization is the regular orbit
quotient of its actual primitive coefficient point. -/
def basedFrameQuotientIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (B : Marked.SchemeBasedRealization P rank b) :
    quotientObjectOfRealization P rank B.realization ≅
      regularQuotientObject (basedAction P rank) (basedPoint P rank B) := by
  rw [quotientObjectOfRealization_eq]
  let Q : QuotientObject (basedAction P rank) T := {
    base := b
    torsor := frameTorsor P rank B.realization
    map := frameCoefficientMap P rank B.realization
    equivariant := frameCoefficientMap_equivariant P rank B.realization }
  let p := basedFrameSection P rank B
  let e : RightTorsor.Iso Q.torsor
      (regularRightTorsor (frameGroup (k := k) (sig := sig) rank) b) :=
    frameGlobalEquivariantIso P rank B.realization p
  have hp : trivializedQuotientPoint Q e = basedPoint P rank B :=
    (trivializedQuotientPoint_section Q e p
      (frameGlobalEquivariantIso_unit P rank B.realization p)).trans
      (basedFrameSection_coefficient P rank B)
  have hi := trivializedQuotientIso Q e
  rw [hp] at hi
  exact hi.symm

/-- Every quotient object has actual local realization preimages on its
original torsor-trivializing fppf cover. These realizations are the actual
universal based family pulled back along the local original orbit points. -/
theorem realizationFrameFunctor_localPreimages (T : Scheme.{u})
    (Q : QuotientObject (basedAction P rank) T) :
    ∃ cover : SchemeDescent.FppfCover.{u,u} T, ∀ i,
      ∃ E : Core (allSchemeRealizations P rank (cover.X i)),
        Nonempty ((realizationFrameFunctor P rank (cover.X i)).obj E ≅
          (quotientPullback (basedAction P rank) (cover.f i)).obj Q) := by
  obtain ⟨cover, trivializations⟩ := Q.torsor.locallyTrivial
  refine ⟨cover, fun i => ?_⟩
  let e := localRegularTorsorIso Q (cover.f i) (Classical.choice (trivializations i))
  let x := trivializedQuotientPoint (Q.baseChange (cover.f i)) e
  let B := basedRealizationOfPoint P rank x
  refine ⟨realizationCoreObject P rank B.realization, ⟨?_⟩⟩
  rw [realizationFrameFunctor_obj_core]
  have hp : basedPoint P rank B = x := basedRealizationOfPoint_point P rank x
  exact basedFrameQuotientIso P rank B ≪≫
    eqToIso (congrArg (regularQuotientObject (basedAction P rank)) hp) ≪≫
      trivializedQuotientIso (Q.baseChange (cover.f i)) e

end
end SHIGURE.RealizationFamilies.Quotient
