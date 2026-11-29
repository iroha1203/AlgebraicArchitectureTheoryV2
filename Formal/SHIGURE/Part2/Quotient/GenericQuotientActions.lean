import Formal.SHIGURE.Part2.Quotient.FrameGroups
import Formal.SHIGURE.Part2.Quotient.SchemePointActions

/-! # Native quotient actions and quotient-object groupoids

Restricting a base-changed action retains the actual scheme morphisms.
Anchored test points record their determined intermediate base map; the
native group-points equivalence transports the action in each such fiber.
The quotient arrows retain every actual equivariant torsor isomorphism.

## Implementation notes

The pointwise construction isolates slice-category bookkeeping from the
native action diagrams. Unit and associativity are proved in arbitrary
Cartesian categories, before specializing to schemes. No effectiveness or
stack condition is included in these constructions.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

/-- Regard the torsor total space as a scheme over the original base. -/
def RightTorsor.totalOverBase {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) : Over S := Over.mk (P.total.hom ≫ T.hom)

/-- Points with the explicit intermediate base map, used only to restrict a slice action. -/
private structure AnchoredPoint {S T : Scheme.{u}} (b : T ⟶ S) (X : Over T) (U : Over S) where
  anchor : U.left ⟶ T
  point : U.left ⟶ X.left
  overT : point ≫ X.hom = anchor
  overS : anchor ≫ b = U.hom

/-- An anchored point is determined by its original scheme morphism. -/
private theorem anchoredPoint_ext {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T} {U : Over S}
    (x y : AnchoredPoint b X U) (h : x.point = y.point) : x = y := by
  cases x with | mk xa xp xt xs =>
    cases y with | mk ya yp yt ys =>
      dsimp at h
      subst yp
      have ha : xa = ya := xt.symm.trans yt
      cases ha
      rfl

/-- The intermediate base map of a test point is determined by its total-space map. -/
private def anchoredPointEquiv {S T : Scheme.{u}} (b : T ⟶ S) (X : Over T) (U : Over S) :
    (U ⟶ (Over.map b).obj X) ≃ AnchoredPoint b X U where
  toFun x := ⟨x.left ≫ X.hom, x.left, rfl, by simpa only [Category.assoc] using x.w⟩
  invFun x := Over.homMk x.point (by
    change x.point ≫ (X.hom ≫ b) = U.hom
    rw [← Category.assoc, x.overT, x.overS])
  left_inv _ := by apply Over.OverMorphism.ext; rfl
  right_inv x := by apply anchoredPoint_ext; rfl

/-- Precomposition of an anchored test point keeps its explicit map to the intermediate base. -/
private def anchoredPointPull {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    {U V : Over S} (f : V ⟶ U) (x : AnchoredPoint b X U) : AnchoredPoint b X V where
  anchor := f.left ≫ x.anchor
  point := f.left ≫ x.point
  overT := by rw [Category.assoc, x.overT]
  overS := by rw [Category.assoc, x.overS]; exact f.w

/-- The native group on an anchored test point is the original group on that test scheme. -/
private def anchoredGroupPoint {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    (G : Grp (Over S)) {U : Over S} (x : AnchoredPoint b X U) :
    (U ⟶ G.X) →* (Over.mk x.anchor ⟶ (groupBaseChange G b).X) := by
  let f : Over.mk (x.anchor ≫ b) ⟶ U := Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ U.hom = x.anchor ≫ b
    rw [Category.id_comp, x.overS])
  exact (groupBaseChangePointsMulEquiv G b (Over.mk x.anchor)).symm.toMonoidHom.comp
    ((yonedaMonObj G.X).map f.op).hom

/-- Read the original scheme morphism of an anchored group point. -/
private theorem anchoredGroupPoint_image {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    (G : Grp (Over S)) {U : Over S} (x : AnchoredPoint b X U) (g : U ⟶ G.X) :
    groupBaseChangePoints G b (Over.mk x.anchor) (anchoredGroupPoint G x g) =
      Over.homMk (U := Over.mk (x.anchor ≫ b)) (V := G.X) g.left
        ((Over.w g).trans x.overS.symm) := by
  dsimp only [anchoredGroupPoint, MonoidHom.comp_apply]
  change (groupBaseChangePointsMulEquiv G b (Over.mk x.anchor))
    ((groupBaseChangePointsMulEquiv G b (Over.mk x.anchor)).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  exact Category.id_comp _

/-- Anchored group points commute with restriction of test schemes. -/
private theorem anchoredGroupPoint_natural {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    (G : Grp (Over S)) {U V : Over S} (f : V ⟶ U) (x : AnchoredPoint b X U)
    (g : U ⟶ G.X) :
    anchoredGroupPoint G (anchoredPointPull f x) (f ≫ g) =
      Over.homMk (U := Over.mk (f.left ≫ x.anchor)) (V := Over.mk x.anchor)
        f.left (by rfl) ≫ anchoredGroupPoint G x g := by
  apply (groupBaseChangePoints G b (Over.mk (f.left ≫ x.anchor))).injective
  rw [groupBaseChangePoints_natural]
  apply Over.OverMorphism.ext
  exact (congrArg (fun z => z.left)
    (anchoredGroupPoint_image G (anchoredPointPull f x) (f ≫ g))).trans
      (congrArg (fun z => f.left ≫ z.left) (anchoredGroupPoint_image G x g)).symm

/-- Pointwise unit law of an action, before any scheme or torsor specialization. -/
private theorem actionPoint_one {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (M X : C) [MonObj M] (a : X ⊗ M ⟶ X)
    (ha : (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) ≫ a = 𝟙 X)
    {U : C} (x : U ⟶ X) : CartesianMonoidalCategory.lift x (1 : U ⟶ M) ≫ a = x := by
  have h : CartesianMonoidalCategory.lift x (1 : U ⟶ M) =
      x ≫ (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]
  rw [h, Category.assoc, Category.assoc, ha, Category.comp_id]

/-- Pointwise multiplication law of an action in an arbitrary Cartesian category. -/
private theorem actionPoint_mul {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (M X : C) [MonObj M] (a : X ⊗ M ⟶ X)
    (ha : (α_ X M M).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫ a = (a ⊗ₘ 𝟙 M) ≫ a)
    {U : C} (x : U ⟶ X) (g h : U ⟶ M) :
    CartesianMonoidalCategory.lift x (g * h) ≫ a =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x g ≫ a) h ≫ a := by
  have hh := congrArg (fun z => CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift x g) h ≫ z) ha
  simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc,
    CartesianMonoidalCategory.lift_lift_associator_hom_assoc, Category.comp_id,
    Hom.mul_def] using hh

/-- Act on points within a fixed intermediate-base fiber. -/
private def anchoredPointAct {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    (G : Grp (Over S)) (a : RightSchemeAction (groupBaseChange G b) X)
    {U : Over S} (x : AnchoredPoint b X U) (g : U ⟶ G.X) : AnchoredPoint b X U where
  anchor := x.anchor
  point := (CartesianMonoidalCategory.lift (Over.homMk (U := Over.mk x.anchor) (V := X) x.point x.overT)
    (anchoredGroupPoint G x g) ≫ a.action).left
  overT := (CartesianMonoidalCategory.lift (Over.homMk (U := Over.mk x.anchor) (V := X) x.point x.overT)
    (anchoredGroupPoint G x g) ≫ a.action).w
  overS := x.overS

/-- The identity group point acts trivially on an anchored point. -/
private theorem anchoredPointAct_one {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    (G : Grp (Over S)) (a : RightSchemeAction (groupBaseChange G b) X)
    {U : Over S} (x : AnchoredPoint b X U) : anchoredPointAct G a x 1 = x := by
  apply anchoredPoint_ext
  change (CartesianMonoidalCategory.lift (Over.homMk (U := Over.mk x.anchor) (V := X) x.point x.overT)
    (anchoredGroupPoint G x 1) ≫ a.action).left = x.point
  rw [(anchoredGroupPoint G x).map_one, actionPoint_one _ _ _ a.unit]
  rfl

/-- The anchored action respects multiplication of group points. -/
private theorem anchoredPointAct_mul {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    (G : Grp (Over S)) (a : RightSchemeAction (groupBaseChange G b) X)
    {U : Over S} (x : AnchoredPoint b X U) (g h : U ⟶ G.X) :
    anchoredPointAct G a x (g * h) = anchoredPointAct G a (anchoredPointAct G a x g) h := by
  apply anchoredPoint_ext
  change (CartesianMonoidalCategory.lift (Over.homMk (U := Over.mk x.anchor) (V := X) x.point x.overT)
    (anchoredGroupPoint G x (g * h)) ≫ a.action).left = _
  rw [(anchoredGroupPoint G x).map_mul, actionPoint_mul _ _ _ a.assoc]
  rfl

/-- The anchored point action commutes with restriction. -/
private theorem anchoredPointAct_natural {S T : Scheme.{u}} {b : T ⟶ S} {X : Over T}
    (G : Grp (Over S)) (a : RightSchemeAction (groupBaseChange G b) X)
    {U V : Over S} (f : V ⟶ U) (x : AnchoredPoint b X U) (g : U ⟶ G.X) :
    anchoredPointAct G a (anchoredPointPull f x) (f ≫ g) =
      anchoredPointPull f (anchoredPointAct G a x g) := by
  apply anchoredPoint_ext
  change (CartesianMonoidalCategory.lift
    (Over.homMk (U := Over.mk (f.left ≫ x.anchor)) (V := X)
      (f.left ≫ x.point) (anchoredPointPull f x).overT)
    (anchoredGroupPoint G (anchoredPointPull f x) (f ≫ g)) ≫ a.action).left =
    f.left ≫ (CartesianMonoidalCategory.lift
      (Over.homMk (U := Over.mk x.anchor) (V := X) x.point x.overT)
      (anchoredGroupPoint G x g) ≫ a.action).left
  rw [anchoredGroupPoint_natural]
  let ft : Over.mk (f.left ≫ x.anchor) ⟶ Over.mk x.anchor := Over.homMk f.left (by rfl)
  have hx : Over.homMk (U := Over.mk (f.left ≫ x.anchor)) (V := X)
      (f.left ≫ x.point) (anchoredPointPull f x).overT =
      ft ≫ Over.homMk (U := Over.mk x.anchor) (V := X) x.point x.overT := by apply Over.OverMorphism.ext; rfl
  rw [hx, ← CartesianMonoidalCategory.comp_lift, Category.assoc]
  rfl

/-- Evaluate the original scheme action on points over the original base. -/
private def originalActionPoint {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    (X : Over T) (a : RightSchemeAction (groupBaseChange G b) X)
    (U : Over S) (x : U ⟶ (Over.map b).obj X) (g : U ⟶ G.X) : U ⟶ (Over.map b).obj X :=
  (anchoredPointEquiv b X U).symm (anchoredPointAct G a (anchoredPointEquiv b X U x) g)

/-- Evaluation of the original action commutes with restriction. -/
private theorem originalActionPoint_natural {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    (X : Over T) (a : RightSchemeAction (groupBaseChange G b) X)
    {U V : Over S} (f : V ⟶ U) (x : U ⟶ (Over.map b).obj X) (g : U ⟶ G.X) :
    originalActionPoint b G X a V (f ≫ x) (f ≫ g) = f ≫ originalActionPoint b G X a U x g := by
  apply (anchoredPointEquiv b X V).injective
  change (anchoredPointEquiv b X V) ((anchoredPointEquiv b X V).symm _) = _
  rw [Equiv.apply_symm_apply]
  change anchoredPointAct G a (anchoredPointPull f (anchoredPointEquiv b X U x)) (f ≫ g) = _
  rw [anchoredPointAct_natural]
  apply anchoredPoint_ext
  rfl

/-- Restrict a base-changed group action to the original base, using anchored test points. -/
@[irreducible] def actionOverOriginalBase {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    (X : Over T) (a : RightSchemeAction (groupBaseChange G b) X) :
    RightSchemeAction G ((Over.map b).obj X) := by
  apply RightSchemeAction.ofPoints G ((Over.map b).obj X) (originalActionPoint b G X a)
  · exact originalActionPoint_natural b G X a
  · intro U x
    change (anchoredPointEquiv b X U).symm
      (anchoredPointAct G a (anchoredPointEquiv b X U x) 1) = x
    rw [anchoredPointAct_one, Equiv.symm_apply_apply]
  · intro U x g h
    change (anchoredPointEquiv b X U).symm
      (anchoredPointAct G a (anchoredPointEquiv b X U x) (g * h)) = _
    rw [anchoredPointAct_mul]
    change _ = (anchoredPointEquiv b X U).symm
      (anchoredPointAct G a ((anchoredPointEquiv b X U) ((anchoredPointEquiv b X U).symm _)) h)
    rw [Equiv.apply_symm_apply]

/-- The action over the original base has the specified pointwise formula. -/
private theorem actionOverOriginalBase_point {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    (X : Over T) (a : RightSchemeAction (groupBaseChange G b) X)
    (U : Over S) (x : U ⟶ (Over.map b).obj X) (g : U ⟶ G.X) :
    CartesianMonoidalCategory.lift x g ≫ (actionOverOriginalBase b G X a).action =
      originalActionPoint b G X a U x g := by
  let R := (Over.map b).obj X
  have h := originalActionPoint_natural b G X a (CartesianMonoidalCategory.lift x g)
    (CartesianMonoidalCategory.fst R G.X) (CartesianMonoidalCategory.snd R G.X)
  dsimp only [R] at h
  rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] at h
  unfold actionOverOriginalBase
  exact h.symm

/-- On an intermediate-base test scheme the restricted action is the original action,
with the actual group base-change point comparison and the actual slice functor. -/
theorem actionOverOriginalBase_points {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    (X : Over T) (a : RightSchemeAction (groupBaseChange G b) X)
    (U : Over T) (x : U ⟶ X) (g : U ⟶ (groupBaseChange G b).X) :
    CartesianMonoidalCategory.lift ((Over.map b).map x) (groupBaseChangePoints G b U g) ≫
        (actionOverOriginalBase b G X a).action =
      (Over.map b).map (CartesianMonoidalCategory.lift x g ≫ a.action) := by
  rw [actionOverOriginalBase_point]
  obtain ⟨U, ⟨⟨⟩⟩, ub⟩ := U
  obtain ⟨xl, xr, xw⟩ := x
  change U ⟶ X.left at xl
  change U ⟶ T at ub
  have hw : xl ≫ X.hom = ub := by simpa using xw
  subst ub
  let z := anchoredPointEquiv b X ((Over.map b).obj (Over.mk (xl ≫ X.hom)))
    ((Over.map b).map (Over.homMk xl rfl : Over.mk (xl ≫ X.hom) ⟶ X))
  have hg : anchoredGroupPoint G z (groupBaseChangePoints G b (Over.mk (xl ≫ X.hom)) g) = g := by
    apply (groupBaseChangePoints G b (Over.mk (xl ≫ X.hom))).injective
    exact (anchoredGroupPoint_image G z _).trans (by
      apply Over.OverMorphism.ext
      rfl)
  apply Over.OverMorphism.ext
  change (CartesianMonoidalCategory.lift (Over.homMk xl rfl : Over.mk (xl ≫ X.hom) ⟶ X)
    (anchoredGroupPoint G z (groupBaseChangePoints G b (Over.mk (xl ≫ X.hom)) g)) ≫ a.action).left = _
  rw [hg]
  rfl

/-- The base-changed torsor action is also the original group's action
over S, using its actual base-change projection. -/
@[irreducible] def RightTorsor.actionOverBase {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) : RightSchemeAction G P.totalOverBase :=
  actionOverOriginalBase T.hom G P.total P.action

/-- The torsor action over the original base evaluates to its actual action over the test base. -/
theorem RightTorsor.actionOverBase_points {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) (U : Over T.left) (x : U ⟶ P.total)
    (g : U ⟶ (groupBaseChange G T.hom).X) :
    CartesianMonoidalCategory.lift ((Over.map T.hom).map x) (groupBaseChangePoints G T.hom U g) ≫
        P.actionOverBase.action =
      (Over.map T.hom).map (CartesianMonoidalCategory.lift x g ≫ P.action.action) := by
  unfold RightTorsor.actionOverBase
  exact actionOverOriginalBase_points T.hom G P.total P.action U x g

/-- Map anchored points along a morphism over the fixed test scheme. -/
private def anchoredPointMap {S T : Scheme.{u}} {b : T ⟶ S} {X Y : Over T}
    (e : X ⟶ Y) {U : Over S} (x : AnchoredPoint b X U) : AnchoredPoint b Y U where
  anchor := x.anchor
  point := x.point ≫ e.left
  overT := by rw [Category.assoc, Over.w e]; exact x.overT
  overS := x.overS

/-- The anchored-point comparison respects maps over the fixed test scheme. -/
private theorem anchoredPointEquiv_map {S T : Scheme.{u}} (b : T ⟶ S)
    {X Y : Over T} (e : X ⟶ Y) (U : Over S) (x : U ⟶ (Over.map b).obj X) :
    anchoredPointEquiv b Y U (x ≫ (Over.map b).map e) =
      anchoredPointMap e (anchoredPointEquiv b X U x) := by
  apply anchoredPoint_ext
  rfl

/-- An equivariant morphism induces equivariant maps on points. -/
private theorem equivariance_onPoints {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y M : C} (a : X ⊗ M ⟶ X) (c : Y ⊗ M ⟶ Y) (e : X ⟶ Y)
    (he : (e ⊗ₘ 𝟙 M) ≫ c = a ≫ e) {U : C} (x : U ⟶ X) (g : U ⟶ M) :
    CartesianMonoidalCategory.lift (x ≫ e) g ≫ c =
      (CartesianMonoidalCategory.lift x g ≫ a) ≫ e := by
  calc
    _ = (CartesianMonoidalCategory.lift x g ≫ (e ⊗ₘ 𝟙 M)) ≫ c := by
      rw [CartesianMonoidalCategory.lift_map, Category.comp_id]
    _ = _ := by rw [Category.assoc, he, ← Category.assoc]

/-- Pointwise equivariance reflects equivariance of the original scheme morphism. -/
private theorem equivariance_of_points {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y M : C} (a : X ⊗ M ⟶ X) (c : Y ⊗ M ⟶ Y) (e : X ⟶ Y)
    (he : ∀ (U : C) (x : U ⟶ X) (g : U ⟶ M),
      CartesianMonoidalCategory.lift (x ≫ e) g ≫ c =
        (CartesianMonoidalCategory.lift x g ≫ a) ≫ e) :
    (e ⊗ₘ 𝟙 M) ≫ c = a ≫ e := by
  have h := he (X ⊗ M) (CartesianMonoidalCategory.fst X M) (CartesianMonoidalCategory.snd X M)
  have hp : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst X M ≫ e)
      (CartesianMonoidalCategory.snd X M) = e ⊗ₘ 𝟙 M := by
    simpa only [Category.comp_id] using
      (CartesianMonoidalCategory.lift_fst_comp_snd_comp e (𝟙 M))
  rw [hp, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] at h
  exact h

/-- An equivariant scheme morphism preserves the anchored point action. -/
private theorem anchoredPointAct_map {S T : Scheme.{u}} {b : T ⟶ S} {X Y : Over T}
    (G : Grp (Over S)) {a : RightSchemeAction (groupBaseChange G b) X}
    {c : RightSchemeAction (groupBaseChange G b) Y} (e : EquivariantIso a c)
    {U : Over S} (x : AnchoredPoint b X U) (g : U ⟶ G.X) :
    anchoredPointAct G c (anchoredPointMap e.iso.hom x) g =
      anchoredPointMap e.iso.hom (anchoredPointAct G a x g) := by
  apply anchoredPoint_ext
  let p : Over.mk x.anchor ⟶ X := Over.homMk x.point x.overT
  let q := anchoredGroupPoint G x g
  have hmap : (Over.homMk (x.point ≫ e.iso.hom.left)
      (anchoredPointMap e.iso.hom x).overT : Over.mk x.anchor ⟶ Y) = p ≫ e.iso.hom := by
    apply Over.OverMorphism.ext
    rfl
  change (CartesianMonoidalCategory.lift
    (Over.homMk (x.point ≫ e.iso.hom.left) (anchoredPointMap e.iso.hom x).overT : Over.mk x.anchor ⟶ Y)
    (anchoredGroupPoint G (anchoredPointMap e.iso.hom x) g) ≫ c.action).left =
      (CartesianMonoidalCategory.lift p q ≫ a.action).left ≫ e.iso.hom.left
  have hg : anchoredGroupPoint G (anchoredPointMap e.iso.hom x) g = q := rfl
  rw [hg, hmap]
  exact congrArg (fun f => f.left) (equivariance_onPoints a.action c.action e.iso.hom e.equivariant p q)

/-- An equivariant scheme morphism preserves the original point action. -/
private theorem originalActionPoint_map {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    {X Y : Over T} {a : RightSchemeAction (groupBaseChange G b) X}
    {c : RightSchemeAction (groupBaseChange G b) Y} (e : EquivariantIso a c)
    (U : Over S) (x : U ⟶ (Over.map b).obj X) (g : U ⟶ G.X) :
    originalActionPoint b G Y c U (x ≫ (Over.map b).map e.iso.hom) g =
      originalActionPoint b G X a U x g ≫ (Over.map b).map e.iso.hom := by
  apply (anchoredPointEquiv b Y U).injective
  change (anchoredPointEquiv b Y U) ((anchoredPointEquiv b Y U).symm _) = _
  rw [Equiv.apply_symm_apply, anchoredPointEquiv_map, anchoredPointEquiv_map, anchoredPointAct_map]
  change _ = anchoredPointMap e.iso.hom
    ((anchoredPointEquiv b X U) ((anchoredPointEquiv b X U).symm _))
  rw [Equiv.apply_symm_apply]

/-- Every actual equivariant isomorphism of the base-changed group actions
restricts to the original group, retaining its original scheme isomorphism. -/
def EquivariantIso.overOriginalBase {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    {X Y : Over T} {a : RightSchemeAction (groupBaseChange G b) X}
    {c : RightSchemeAction (groupBaseChange G b) Y} (e : EquivariantIso a c) :
    EquivariantIso (actionOverOriginalBase b G X a) (actionOverOriginalBase b G Y c) where
  iso := (Over.map b).mapIso e.iso
  equivariant := by
    apply equivariance_of_points
    intro U x g
    rw [actionOverOriginalBase_point, actionOverOriginalBase_point]
    exact originalActionPoint_map b G e U x g

/-- Objects of the quotient stack in Theorem 6.7, including their actual
coefficient-base map and right-equivariant map to the acted-on scheme. -/
structure QuotientObject {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) where
  base : T ⟶ S
  torsor : RightTorsor G (Over.mk base)
  map : torsor.totalOverBase ⟶ X
  equivariant : (map ⊗ₘ 𝟙 G.X) ≫ action.action = torsor.actionOverBase.action ≫ map

/-- Quotient arrows are equivariant torsor isomorphisms over the same
test scheme which preserve the map to X; arbitrary quotient-object
isomorphisms are retained, not only equality of chosen representatives. -/
structure QuotientObject.Hom {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {T : Scheme.{u}} (P Q : QuotientObject action T) where
  base_eq : P.base = Q.base
  iso : EquivariantIso P.torsor.actionOverBase Q.torsor.actionOverBase
  overTest : iso.iso.hom.left ≫ Q.torsor.total.hom = P.torsor.total.hom
  preservesMap : iso.iso.hom ≫ Q.map = P.map

/-- Identity is equivariant for any right scheme action. -/
def EquivariantIso.refl {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) : EquivariantIso a a where
  iso := Iso.refl X
  equivariant := by simp

/-- Composition preserves the actual equivariance square. -/
def EquivariantIso.trans {S : Scheme.{u}} {G : Grp (Over S)} {X Y Z : Over S}
    {a : RightSchemeAction G X} {b : RightSchemeAction G Y} {c : RightSchemeAction G Z}
    (f : EquivariantIso a b) (g : EquivariantIso b c) : EquivariantIso a c where
  iso := f.iso ≪≫ g.iso
  equivariant := by
    change ((f.iso.hom ≫ g.iso.hom) ⊗ₘ 𝟙 G.X) ≫ c.action = _
    rw [← Category.id_comp (𝟙 G.X), ← tensorHom_comp_tensorHom,
      Category.assoc, g.equivariant, ← Category.assoc, f.equivariant, Category.assoc]
    rfl

/-- The inverse square follows by cancelling the two isomorphisms. -/
def EquivariantIso.symm {S : Scheme.{u}} {G : Grp (Over S)} {X Y : Over S}
    {a : RightSchemeAction G X} {b : RightSchemeAction G Y}
    (f : EquivariantIso a b) : EquivariantIso b a where
  iso := f.iso.symm
  equivariant := by
    apply (cancel_mono f.iso.hom).mp
    rw [Category.assoc, ← f.equivariant, ← Category.assoc,
      tensorHom_comp_tensorHom]
    simp

/-- Quotient morphisms are determined by their underlying torsor isomorphisms. -/
@[ext] theorem QuotientObject.Hom.ext {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {T : Scheme.{u}} {P Q : QuotientObject action T}
    (f g : QuotientObject.Hom P Q) (h : f.iso.iso = g.iso.iso) : f = g := by
  cases f with | mk fb fi ft fm =>
    cases g with | mk gb gi gt gm =>
      cases fi with | mk fii fie =>
        cases gi with | mk gii gie =>
          dsimp at h
          subst gii
          rfl

/-- Composition is composition of the actual equivariant torsor isomorphisms. -/
instance QuotientObject.category {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) : Category.{u} (QuotientObject action T) where
  Hom := QuotientObject.Hom
  id P := ⟨rfl, EquivariantIso.refl _, Category.id_comp _, Category.id_comp _⟩
  comp f g := {
    base_eq := f.base_eq.trans g.base_eq
    iso := f.iso.trans g.iso
    overTest := by
      change (f.iso.iso.hom.left ≫ g.iso.iso.hom.left) ≫ _ = _
      rw [Category.assoc, g.overTest, f.overTest]
    preservesMap := by
      change (f.iso.iso.hom ≫ g.iso.iso.hom) ≫ _ = _
      rw [Category.assoc, g.preservesMap, f.preservesMap] }
  id_comp f := by apply QuotientObject.Hom.ext; apply Iso.ext; simp [EquivariantIso.trans, EquivariantIso.refl]
  comp_id f := by apply QuotientObject.Hom.ext; apply Iso.ext; simp [EquivariantIso.trans, EquivariantIso.refl]
  assoc f g h := by apply QuotientObject.Hom.ext; apply Iso.ext; simp [EquivariantIso.trans]

/-- All quotient arrows are isomorphisms because their torsor maps are. -/
instance QuotientObject.isGroupoid {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (T : Scheme.{u}) : IsGroupoid (QuotientObject action T) := by
  refine ⟨fun {P Q} f => ?_⟩
  let g : Q ⟶ P := {
    base_eq := f.base_eq.symm
    iso := f.iso.symm
    overTest := by
      apply (cancel_epi f.iso.iso.hom.left).mp
      change (f.iso.iso.hom.left ≫ f.iso.iso.inv.left) ≫ P.torsor.total.hom = _
      have h := congrArg (fun z => z.left) f.iso.iso.hom_inv_id
      change f.iso.iso.hom.left ≫ f.iso.iso.inv.left = 𝟙 _ at h
      rw [h, Category.id_comp, f.overTest]
    preservesMap := by
      apply (cancel_epi f.iso.iso.hom).mp
      change f.iso.iso.hom ≫ f.iso.iso.inv ≫ P.map = _
      rw [Iso.hom_inv_id_assoc, f.preservesMap] }
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply QuotientObject.Hom.ext
    apply Iso.ext
    exact f.iso.iso.hom_inv_id
  · apply QuotientObject.Hom.ext
    apply Iso.ext
    exact f.iso.iso.inv_hom_id

/-- Projection defines the right unit law in every Cartesian category. -/
private theorem trivialAction_unit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X M : C) [MonObj M] :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) ≫ CartesianMonoidalCategory.fst X M = 𝟙 X := by
  rw [CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
    CartesianMonoidalCategory.rightUnitor_inv_fst]

/-- Projection defines the right associativity law in every Cartesian category. -/
private theorem trivialAction_assoc {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X M : C) [MonObj M] :
    (α_ X M M).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫ CartesianMonoidalCategory.fst X M =
      (CartesianMonoidalCategory.fst X M ⊗ₘ 𝟙 M) ≫ CartesianMonoidalCategory.fst X M := by
  rw [CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
    CartesianMonoidalCategory.associator_hom_fst,
    CartesianMonoidalCategory.tensorHom_fst]

/-- The scheme point carries its unique right action by any group scheme. -/
def pointAction {S : Scheme.{u}} (G : Grp (Over S)) :
    RightSchemeAction G (Over.mk (𝟙 S)) where
  action := CartesianMonoidalCategory.fst _ _
  unit := trivialAction_unit _ _
  assoc := trivialAction_assoc _ _

/-- Every scheme over the base admits the trivial right action. -/
def trivialAction {S : Scheme.{u}} (G : Grp (Over S)) (X : Over S) :
    RightSchemeAction G X where
  action := CartesianMonoidalCategory.fst X G.X
  unit := trivialAction_unit _ _
  assoc := trivialAction_assoc _ _


end
end SHIGURE.StackGeometry
