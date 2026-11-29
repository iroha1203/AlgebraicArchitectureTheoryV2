import Formal.SHIGURE.Part2.Quotient.TorsorObjectGluing

/-! # Native actions on geometrically descended quotient totals

Theorem 6.7: the original equivariant quotient transitions glue the
local torsor actions on the actual geometrically descended total space.
Actual chart pullback squares retain the original test projections.

## Implementation notes
Compatibility of action values is proved on arbitrary factorized test
points using the original quotient transition. Scheme maps then descend
by fppf subcanonicity. Native action laws and preservation equations are
checked through the same actual covering charts.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u v

variable {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
variable {action : RightSchemeAction G X} {cover : SchemeDescent.FppfCover.{u,v} T}
variable {D : (quotientPseudofunctor action).DescentData cover.f}

/-- The actual descended total, regarded over the original coefficient base. -/
def QuotientTotalGeometry.overBase (Q : QuotientTotalGeometry action cover D) : Over S :=
  (Over.map Q.base).obj Q.total

/-- Every original total chart is a native map over the coefficient base. -/
def QuotientTotalGeometry.chartOverBase (Q : QuotientTotalGeometry action cover D)
    (i : cover.I₀) : (D.obj i).torsor.totalOverBase ⟶ Q.overBase :=
  Over.homMk (Q.chart i) (by
    change Q.chart i ≫ (Q.total.hom ≫ Q.base) =
      (D.obj i).torsor.total.hom ≫ (D.obj i).base
    rw [← Category.assoc, (Q.chart_isPullback i).w, Category.assoc, Q.base_eq])

/-- The original quotient overlap map has the same actual chart equation
in the coefficient-base slice category. -/
theorem QuotientTotalGeometry.transition_overBase (Q : QuotientTotalGeometry action cover D)
    {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
    (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (D.hom q p r hp hr).iso.iso.hom ≫
      (D.obj j).torsor.baseChangeProjection r ≫ Q.chartOverBase j =
        (D.obj i).torsor.baseChangeProjection p ≫ Q.chartOverBase i := by
  apply Over.OverMorphism.ext
  exact Q.transition q p r hp hr

/-- Evaluate a native right action on its actual slice-valued points. -/
private def nativePointAct {Z : Over S} (a : RightSchemeAction G Z) {U : Over S}
    (x : U ⟶ Z) (g : U ⟶ G.X) : U ⟶ Z :=
  CartesianMonoidalCategory.lift x g ≫ a.action

/-- Native point actions commute with precomposition. -/
private theorem nativePointAct_natural {Z : Over S} (a : RightSchemeAction G Z)
    {U V : Over S} (f : V ⟶ U) (x : U ⟶ Z) (g : U ⟶ G.X) :
    nativePointAct a (f ≫ x) (f ≫ g) = f ≫ nativePointAct a x g := by
  unfold nativePointAct
  rw [← CartesianMonoidalCategory.comp_lift, Category.assoc]

/-- Original equivariance carries actual action values to actual action values. -/
private theorem nativePointAct_map {Z W : Over S}
    {a : RightSchemeAction G Z} {c : RightSchemeAction G W} (e : EquivariantIso a c)
    {U : Over S} (x : U ⟶ Z) (g : U ⟶ G.X) :
    nativePointAct a x g ≫ e.iso.hom = nativePointAct c (x ≫ e.iso.hom) g := by
  unfold nativePointAct
  rw [Category.assoc, ← e.equivariant, ← Category.assoc,
    CartesianMonoidalCategory.lift_map, Category.comp_id]

/-- Original local torsor action values have the same glued image
whenever their original points have the same glued image. -/
theorem QuotientTotalGeometry.chartAction_compatible
    (Q : QuotientTotalGeometry action cover D) {i j : cover.I₀}
    (U : Over S) (x : U ⟶ (D.obj i).torsor.totalOverBase)
    (y : U ⟶ (D.obj j).torsor.totalOverBase) (g : U ⟶ G.X)
    (equal : x ≫ Q.chartOverBase i = y ≫ Q.chartOverBase j) :
    nativePointAct (D.obj i).torsor.actionOverBase x g ≫ Q.chartOverBase i =
      nativePointAct (D.obj j).torsor.actionOverBase y g ≫ Q.chartOverBase j := by
  let p := x.left ≫ (D.obj i).torsor.total.hom
  let r := y.left ≫ (D.obj j).torsor.total.hom
  let q := p ≫ cover.f i
  have hr : r ≫ cover.f j = q := by
    have h := congrArg (fun z => z.left ≫ Q.total.hom) equal.symm
    change (y.left ≫ Q.chart j) ≫ Q.total.hom =
      (x.left ≫ Q.chart i) ≫ Q.total.hom at h
    simpa only [Category.assoc, (Q.chart_isPullback i).w,
      (Q.chart_isPullback j).w] using h
  let xp : U ⟶ ((D.obj i).baseChange p).torsor.totalOverBase :=
    Over.homMk (pullback.lift x.left (𝟙 U.left) (by rw [Category.id_comp])) (by
      change pullback.lift x.left (𝟙 U.left) _ ≫
        (pullback.snd (D.obj i).torsor.total.hom p ≫ (p ≫ (D.obj i).base)) = U.hom
      rw [← Category.assoc, pullback.lift_snd, Category.id_comp]
      exact x.w)
  let yp : U ⟶ ((D.obj j).baseChange r).torsor.totalOverBase :=
    Over.homMk (pullback.lift y.left (𝟙 U.left) (by rw [Category.id_comp])) (by
      change pullback.lift y.left (𝟙 U.left) _ ≫
        (pullback.snd (D.obj j).torsor.total.hom r ≫ (r ≫ (D.obj j).base)) = U.hom
      rw [← Category.assoc, pullback.lift_snd, Category.id_comp]
      exact y.w)
  have hx : xp ≫ (D.obj i).torsor.baseChangeProjection p = x := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  have hy : yp ≫ (D.obj j).torsor.baseChangeProjection r = y := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  have xy : xp ≫ (D.hom q p r rfl hr).iso.iso.hom = yp := by
    apply Over.OverMorphism.ext
    apply Q.point_transition q p r rfl hr xp.left yp.left
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    · simpa only [xp, yp, Over.homMk_left, ← Category.assoc, pullback.lift_fst]
        using congrArg (fun z => z.left) equal
  have he := nativePointAct_map (D.hom q p r rfl hr).iso xp g
  rw [xy] at he
  change nativePointAct ((D.obj i).baseChange p).torsor.actionOverBase xp g ≫
    (D.hom q p r rfl hr).iso.iso.hom =
      nativePointAct ((D.obj j).baseChange r).torsor.actionOverBase yp g at he
  have projectAction (i : cover.I₀) (p : U.left ⟶ cover.X i)
      (z : U ⟶ ((D.obj i).baseChange p).torsor.totalOverBase) :
      nativePointAct ((D.obj i).baseChange p).torsor.actionOverBase z g ≫
        (D.obj i).torsor.baseChangeProjection p =
      nativePointAct (D.obj i).torsor.actionOverBase
        (z ≫ (D.obj i).torsor.baseChangeProjection p) g := by
    unfold nativePointAct
    change CartesianMonoidalCategory.lift z g ≫
      ((D.obj i).torsor.baseChange p).actionOverBase.action ≫
        (D.obj i).torsor.baseChangeProjection p = _
    rw [← (D.obj i).torsor.baseChangeProjection_equivariant p,
      ← Category.assoc, CartesianMonoidalCategory.lift_map, Category.comp_id]
  calc
    _ = (nativePointAct ((D.obj i).baseChange p).torsor.actionOverBase xp g ≫
        (D.obj i).torsor.baseChangeProjection p) ≫ Q.chartOverBase i := by
      rw [projectAction, hx]
    _ = nativePointAct ((D.obj i).baseChange p).torsor.actionOverBase xp g ≫
        ((D.hom q p r rfl hr).iso.iso.hom ≫
          (D.obj j).torsor.baseChangeProjection r ≫ Q.chartOverBase j) := by
      rw [Category.assoc, Q.transition_overBase]
    _ = (nativePointAct ((D.obj j).baseChange r).torsor.actionOverBase yp g ≫
        (D.obj j).torsor.baseChangeProjection r) ≫ Q.chartOverBase j := by
      rw [← Category.assoc, ← Category.assoc, he, Category.assoc]
    _ = _ := by rw [projectAction, hy]

/-- The native fppf pullback of the original total charts along a test point. -/
private def actionPointCover (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) : SchemeDescent.FppfCover.{u,v} U.left :=
  Q.totalCover.pullback₁ x.left

/-- A member of the actual point cover, with its induced coefficient map. -/
private def actionPointChart (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (i : cover.I₀) : Over S :=
  Over.mk ((actionPointCover Q x).f i ≫ U.hom)

/-- The actual cover projection as a map over the coefficient base. -/
private def actionPointChartProjection (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (i : cover.I₀) : actionPointChart Q x i ⟶ U :=
  Over.homMk ((actionPointCover Q x).f i) rfl

/-- The original local total point supplied by the actual pullback chart. -/
private def actionPointChartLift (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (i : cover.I₀) :
    actionPointChart Q x i ⟶ (D.obj i).torsor.totalOverBase :=
  Over.homMk (Q.totalCover.pullbackHom x.left i) (by
    change Q.totalCover.pullbackHom x.left i ≫ (D.obj i).torsor.totalOverBase.hom =
      (actionPointCover Q x).f i ≫ U.hom
    have hw : Q.chart i ≫ Q.overBase.hom = (D.obj i).torsor.totalOverBase.hom :=
      (Q.chartOverBase i).w
    have hm : Q.totalCover.pullbackHom x.left i ≫ Q.chart i =
        (actionPointCover Q x).f i ≫ x.left := Q.totalCover.pullbackHom_map x.left i
    rw [← hw, ← Category.assoc, hm, Category.assoc]
    exact congrArg (fun a => (actionPointCover Q x).f i ≫ a) x.w)

/-- Every original local point has exactly the prescribed global image. -/
private theorem actionPointChartLift_chart (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (i : cover.I₀) :
    actionPointChartLift Q x i ≫ Q.chartOverBase i = actionPointChartProjection Q x i ≫ x := by
  apply Over.OverMorphism.ext
  exact Q.totalCover.pullbackHom_map x.left i

/-- The original local action value, mapped to the actual descended total. -/
private def actionPointLocalMap (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) (i : cover.I₀) :
    actionPointChart Q x i ⟶ Q.overBase :=
  nativePointAct (D.obj i).torsor.actionOverBase (actionPointChartLift Q x i)
    (actionPointChartProjection Q x i ≫ g) ≫ Q.chartOverBase i

/-- Original quotient equivariance proves compatibility of the actual
local action maps on the pulled-back fppf total cover. -/
private theorem actionPointLocalMap_compatible (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) :
    Presieve.Arrows.Compatible (yoneda.obj Q.total.left) (actionPointCover Q x).f
      (fun i => (actionPointLocalMap Q x g i).left) := by
  intro i j V f h equal
  let W : Over S := Over.mk ((f ≫ (actionPointCover Q x).f i) ≫ U.hom)
  let fs : W ⟶ actionPointChart Q x i := Over.homMk f (Category.assoc _ _ _).symm
  let hs : W ⟶ actionPointChart Q x j := Over.homMk h (by
    change h ≫ ((actionPointCover Q x).f j ≫ U.hom) =
      (f ≫ (actionPointCover Q x).f i) ≫ U.hom
    rw [← Category.assoc, equal])
  have hp : fs ≫ actionPointChartProjection Q x i =
      hs ≫ actionPointChartProjection Q x j := by
    apply Over.OverMorphism.ext
    exact equal
  have hc : (fs ≫ actionPointChartLift Q x i) ≫ Q.chartOverBase i =
      (hs ≫ actionPointChartLift Q x j) ≫ Q.chartOverBase j := by
    simp only [Category.assoc, actionPointChartLift_chart]
    exact congrArg (fun a => a ≫ x) hp
  have he := Q.chartAction_compatible W
    (fs ≫ actionPointChartLift Q x i) (hs ≫ actionPointChartLift Q x j)
    ((fs ≫ actionPointChartProjection Q x i) ≫ g) hc
  have hi := nativePointAct_natural (D.obj i).torsor.actionOverBase fs
    (actionPointChartLift Q x i) (actionPointChartProjection Q x i ≫ g)
  have hj := nativePointAct_natural (D.obj j).torsor.actionOverBase hs
    (actionPointChartLift Q x j) (actionPointChartProjection Q x j ≫ g)
  simp only [Category.assoc] at hi hj he
  have hg := congrArg (fun a => a ≫ g) hp
  simp only [Category.assoc] at hg
  rw [hi, hg, hj] at he
  exact congrArg (fun m => m.left) he

/-- Fppf subcanonicity constructs the actual global action value as a scheme map. -/
private def actionPointMap (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) : U.left ⟶ Q.total.left :=
  Classical.choose (SchemeDescent.fppfSchemeMaps_existUnique (actionPointCover Q x)
    (fun i => (actionPointLocalMap Q x g i).left) (actionPointLocalMap_compatible Q x g))

/-- The actual global value recovers every original local action value. -/
private theorem actionPointMap_local (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) (i : cover.I₀) :
    (actionPointCover Q x).f i ≫ actionPointMap Q x g = (actionPointLocalMap Q x g i).left :=
  (Classical.choose_spec (SchemeDescent.fppfSchemeMaps_existUnique (actionPointCover Q x)
    (fun i => (actionPointLocalMap Q x g i).left) (actionPointLocalMap_compatible Q x g))).1 i

/-- The descended action value is an actual point over the coefficient base. -/
def QuotientTotalGeometry.pointAction (Q : QuotientTotalGeometry action cover D)
    (U : Over S) (x : U ⟶ Q.overBase) (g : U ⟶ G.X) : U ⟶ Q.overBase :=
  Over.homMk (actionPointMap Q x g) (by
    apply SchemeDescent.fppfCover_hom_ext (actionPointCover Q x)
    intro i
    rw [← Category.assoc, actionPointMap_local]
    exact (actionPointLocalMap Q x g i).w)

/-- The native point-cover projection recovers the original local action. -/
private theorem pointAction_chart (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) (i : cover.I₀) :
    actionPointChartProjection Q x i ≫ Q.pointAction U x g = actionPointLocalMap Q x g i := by
  apply Over.OverMorphism.ext
  exact actionPointMap_local Q x g i

/-- Every factorization through a point-cover member recovers that original
local action value, with the original group point restricted by precomposition. -/
private theorem pointAction_coverFactor (Q : QuotientTotalGeometry action cover D)
    {U V : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) (f : V ⟶ U)
    (i : cover.I₀) (t : V.left ⟶ (actionPointCover Q x).X i)
    (ht : t ≫ (actionPointCover Q x).f i = f.left) :
    ∃ z : V ⟶ (D.obj i).torsor.totalOverBase,
      z.left = t ≫ Q.totalCover.pullbackHom x.left i ∧
      f ≫ Q.pointAction U x g = nativePointAct (D.obj i).torsor.actionOverBase z (f ≫ g) ≫
        Q.chartOverBase i := by
  let ts : V ⟶ actionPointChart Q x i := Over.homMk t (by
    change t ≫ ((actionPointCover Q x).f i ≫ U.hom) = V.hom
    rw [← Category.assoc, ht]
    exact f.w)
  have hts : ts ≫ actionPointChartProjection Q x i = f := by
    apply Over.OverMorphism.ext
    exact ht
  refine ⟨ts ≫ actionPointChartLift Q x i, rfl, ?_⟩
  calc
    _ = ts ≫ (actionPointChartProjection Q x i ≫ Q.pointAction U x g) := by
      rw [← Category.assoc, hts]
    _ = ts ≫ actionPointLocalMap Q x g i := by rw [pointAction_chart]
    _ = nativePointAct (D.obj i).torsor.actionOverBase
        (ts ≫ actionPointChartLift Q x i)
        (ts ≫ (actionPointChartProjection Q x i ≫ g)) ≫ Q.chartOverBase i := by
      unfold actionPointLocalMap
      rw [nativePointAct_natural, Category.assoc]
    _ = _ := by rw [← Category.assoc, hts]

/-- Every original local point factorization recovers its original action
value. This formula applies to arbitrary further test morphisms. -/
theorem QuotientTotalGeometry.pointAction_factor (Q : QuotientTotalGeometry action cover D)
    {U V : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) (f : V ⟶ U)
    (i : cover.I₀) (z : V ⟶ (D.obj i).torsor.totalOverBase)
    (hz : z ≫ Q.chartOverBase i = f ≫ x) :
    f ≫ Q.pointAction U x g = nativePointAct (D.obj i).torsor.actionOverBase z (f ≫ g) ≫
      Q.chartOverBase i := by
  let t : V.left ⟶ (actionPointCover Q x).X i :=
    pullback.lift f.left z.left (by exact (congrArg (fun m => m.left) hz).symm)
  obtain ⟨z', hleft, he⟩ := pointAction_coverFactor Q x g f i t (pullback.lift_fst _ _ _)
  have hzz : z' = z := by
    apply Over.OverMorphism.ext
    exact hleft.trans (pullback.lift_snd _ _ _)
  rw [hzz] at he
  exact he

/-- The Cartesian unit diagram implies the pointwise unit law. -/
private theorem cartesianAction_one {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (M Z : C) [MonObj M] (a : Z ⊗ M ⟶ Z)
    (unit : (ρ_ Z).inv ≫ (𝟙 Z ⊗ₘ MonObj.one) ≫ a = 𝟙 Z)
    {U : C} (x : U ⟶ Z) : CartesianMonoidalCategory.lift x (1 : U ⟶ M) ≫ a = x := by
  have h : CartesianMonoidalCategory.lift x (1 : U ⟶ M) =
      x ≫ (ρ_ Z).inv ≫ (𝟙 Z ⊗ₘ MonObj.one) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]
  rw [h, Category.assoc, Category.assoc, unit, Category.comp_id]

/-- Pointwise unit of a native right action. -/
private theorem nativePointAct_one {Z : Over S} (a : RightSchemeAction G Z)
    {U : Over S} (x : U ⟶ Z) : nativePointAct a x 1 = x :=
  cartesianAction_one G.X Z a.action a.unit x

/-- Pointwise multiplication of a native right action. -/
private theorem nativePointAct_mul {Z : Over S} (a : RightSchemeAction G Z)
    {U : Over S} (x : U ⟶ Z) (g h : U ⟶ G.X) :
    nativePointAct a x (g * h) = nativePointAct a (nativePointAct a x g) h := by
  have hh := congrArg (fun z => CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift x g) h ≫ z) a.assoc
  simpa only [nativePointAct, Category.assoc, CartesianMonoidalCategory.lift_map_assoc,
    CartesianMonoidalCategory.lift_lift_associator_hom_assoc, Category.comp_id,
    Hom.mul_def] using hh

/-- Equality of coefficient-base points is detected by the actual point cover. -/
private theorem actionPointCover_hom_ext (Q : QuotientTotalGeometry action cover D)
    {U Y : Over S} (x : U ⟶ Q.overBase) {f g : U ⟶ Y}
    (equal : ∀ i, actionPointChartProjection Q x i ≫ f =
      actionPointChartProjection Q x i ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply SchemeDescent.fppfCover_hom_ext (actionPointCover Q x)
  intro i
  exact congrArg (fun z => z.left) (equal i)

/-- Glued action values commute with every actual test morphism. -/
theorem QuotientTotalGeometry.pointAction_natural (Q : QuotientTotalGeometry action cover D)
    {U V : Over S} (f : V ⟶ U) (x : U ⟶ Q.overBase) (g : U ⟶ G.X) :
    Q.pointAction V (f ≫ x) (f ≫ g) = f ≫ Q.pointAction U x g := by
  apply actionPointCover_hom_ext Q (f ≫ x)
  intro i
  let k := actionPointChartProjection Q (f ≫ x) i
  let z := actionPointChartLift Q (f ≫ x) i
  have hz : z ≫ Q.chartOverBase i = k ≫ (f ≫ x) :=
    actionPointChartLift_chart Q (f ≫ x) i
  have h₁ := Q.pointAction_factor (f ≫ x) (f ≫ g) k i z hz
  have h₂ := Q.pointAction_factor x g (k ≫ f) i z
    (by simpa only [Category.assoc] using hz)
  simpa only [Category.assoc] using h₁.trans h₂.symm

/-- The glued action has the actual native group unit law. -/
theorem QuotientTotalGeometry.pointAction_one (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) : Q.pointAction U x 1 = x := by
  apply actionPointCover_hom_ext Q x
  intro i
  let k := actionPointChartProjection Q x i
  let z := actionPointChartLift Q x i
  have h := Q.pointAction_factor x 1 k i z (actionPointChartLift_chart Q x i)
  have hunit : k ≫ (1 : U ⟶ G.X) = 1 :=
    ((yonedaMonObj G.X).map k.op).hom.map_one
  rw [hunit, nativePointAct_one] at h
  exact h.trans (actionPointChartLift_chart Q x i)

/-- The glued action has the actual native group multiplication law. -/
theorem QuotientTotalGeometry.pointAction_mul (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g h : U ⟶ G.X) :
    Q.pointAction U x (g * h) = Q.pointAction U (Q.pointAction U x g) h := by
  apply actionPointCover_hom_ext Q x
  intro i
  let k := actionPointChartProjection Q x i
  let z := actionPointChartLift Q x i
  have hg := Q.pointAction_factor x g k i z (actionPointChartLift_chart Q x i)
  have hgh := Q.pointAction_factor x (g * h) k i z (actionPointChartLift_chart Q x i)
  have hh := Q.pointAction_factor (Q.pointAction U x g) h k i
    (nativePointAct (D.obj i).torsor.actionOverBase z (k ≫ g)) hg.symm
  have hmul : k ≫ (g * h) = (k ≫ g) * (k ≫ h) :=
    ((yonedaMonObj G.X).map k.op).hom.map_mul g h
  rw [hmul, nativePointAct_mul] at hgh
  exact hgh.trans hh.symm

/-- The local torsor actions descend to an actual action of the original
coefficient-base group on the actual descended total scheme. -/
def QuotientTotalGeometry.actionOverBase (Q : QuotientTotalGeometry action cover D) :
    RightSchemeAction G Q.overBase :=
  RightSchemeAction.ofPoints G Q.overBase Q.pointAction
    (fun f x g => Q.pointAction_natural f x g)
    (fun U x => by simpa only [← Hom.one_def] using Q.pointAction_one x)
    (fun U x g h => by simpa only [← Hom.mul_def] using Q.pointAction_mul x g h)

/-- The native action evaluates to the glued point action on every test. -/
theorem QuotientTotalGeometry.actionOverBase_points (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) :
    nativePointAct Q.actionOverBase x g = Q.pointAction U x g := by
  unfold nativePointAct
  change CartesianMonoidalCategory.lift x g ≫ Q.pointAction _
    (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _) = _
  rw [← Q.pointAction_natural]
  simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]

/-- The local maps to the acted-on scheme are the actual chart restrictions. -/
theorem QuotientTotalGeometry.chartOverBase_map (Q : QuotientTotalGeometry action cover D)
    (i : cover.I₀) : Q.chartOverBase i ≫ Q.map = (D.obj i).map := by
  apply Over.OverMorphism.ext
  exact Q.map_local i

/-- Every original total chart is equivariant for the original native group. -/
theorem QuotientTotalGeometry.chart_equivariant (Q : QuotientTotalGeometry action cover D)
    (i : cover.I₀) :
    (Q.chartOverBase i ⊗ₘ 𝟙 G.X) ≫ Q.actionOverBase.action =
      (D.obj i).torsor.actionOverBase.action ≫ Q.chartOverBase i := by
  let U := (D.obj i).torsor.totalOverBase ⊗ G.X
  let x : U ⟶ (D.obj i).torsor.totalOverBase := CartesianMonoidalCategory.fst _ _
  let g : U ⟶ G.X := CartesianMonoidalCategory.snd _ _
  have ht : (Q.chartOverBase i ⊗ₘ 𝟙 G.X) =
      CartesianMonoidalCategory.lift (x ≫ Q.chartOverBase i) g := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    all_goals rfl
  rw [ht]
  change nativePointAct Q.actionOverBase (x ≫ Q.chartOverBase i) g = _
  rw [Q.actionOverBase_points]
  have h := Q.pointAction_factor (x ≫ Q.chartOverBase i) g (𝟙 U) i x
    (Category.id_comp _).symm
  simpa only [Category.id_comp, nativePointAct, x, g, CartesianMonoidalCategory.lift_fst_snd] using h

/-- Native point action on a torsor preserves its actual test-base projection. -/
private theorem torsorPointAct_overTest {B : Over S} (P : RightTorsor G B)
    {U : Over S} (x : U ⟶ P.totalOverBase) (g : U ⟶ G.X) :
    (nativePointAct P.actionOverBase x g).left ≫ P.total.hom = x.left ≫ P.total.hom := by
  change ((CartesianMonoidalCategory.lift x g).left ≫ P.actionOverBase.action.left) ≫
    P.total.hom = _
  rw [Category.assoc, P.actionOverBase_overTest, ← Category.assoc]
  exact congrArg (fun f => f ≫ P.total.hom)
    (congrArg (fun f => f.left) (CartesianMonoidalCategory.lift_fst x g))

/-- The glued action retains the actual map to the test scheme. -/
theorem QuotientTotalGeometry.pointAction_overTest (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) :
    (Q.pointAction U x g).left ≫ Q.total.hom = x.left ≫ Q.total.hom := by
  apply SchemeDescent.fppfCover_hom_ext (actionPointCover Q x)
  intro i
  let k := actionPointChartProjection Q x i
  let z := actionPointChartLift Q x i
  have h := congrArg (fun f => f.left ≫ Q.total.hom)
    (Q.pointAction_factor x g k i z (actionPointChartLift_chart Q x i))
  have hz := congrArg (fun f => f.left ≫ Q.total.hom) (actionPointChartLift_chart Q x i)
  change (k.left ≫ (Q.pointAction U x g).left) ≫ Q.total.hom =
    ((nativePointAct (D.obj i).torsor.actionOverBase z (k ≫ g)).left ≫ Q.chart i) ≫
      Q.total.hom at h
  change (z.left ≫ Q.chart i) ≫ Q.total.hom = (k.left ≫ x.left) ≫ Q.total.hom at hz
  have ha : ((nativePointAct (D.obj i).torsor.actionOverBase z (k ≫ g)).left ≫
      Q.chart i) ≫ Q.total.hom = (z.left ≫ Q.chart i) ≫ Q.total.hom := by
    rw [Category.assoc, (Q.chart_isPullback i).w, ← Category.assoc,
      torsorPointAct_overTest, Category.assoc, ← (Q.chart_isPullback i).w,
      ← Category.assoc]
  simpa only [Category.assoc] using (h.trans ha).trans hz

/-- The actual native action morphism preserves the original test projection. -/
theorem QuotientTotalGeometry.actionOverBase_overTest (Q : QuotientTotalGeometry action cover D) :
    Q.actionOverBase.action.left ≫ Q.total.hom =
      (CartesianMonoidalCategory.fst Q.overBase G.X).left ≫ Q.total.hom := by
  have h := Q.pointAction_overTest
    (CartesianMonoidalCategory.fst Q.overBase G.X) (CartesianMonoidalCategory.snd Q.overBase G.X)
  rw [← Q.actionOverBase_points] at h
  simpa only [nativePointAct, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] using h

/-- The descended native action of the actual group pulled back to the test base. -/
def QuotientTotalGeometry.nativeAction (Q : QuotientTotalGeometry action cover D) :
    RightSchemeAction (groupBaseChange G Q.base) Q.total :=
  RightSchemeAction.overTest Q.base Q.total Q.actionOverBase Q.actionOverBase_overTest

/-- Returning the native test-base action to the original coefficient
base recovers the actual glued action morphism. -/
theorem QuotientTotalGeometry.nativeAction_overBase (Q : QuotientTotalGeometry action cover D) :
    (actionOverOriginalBase Q.base G Q.total Q.nativeAction).action = Q.actionOverBase.action :=
  RightSchemeAction.actionOverOriginalBase_overTest Q.base Q.total Q.actionOverBase
    Q.actionOverBase_overTest

/-- Every original point action carries the local map to its original acted-on value. -/
private theorem nativePointAct_hom {Z W : Over S}
    (a : RightSchemeAction G Z) (c : RightSchemeAction G W) (m : Z ⟶ W)
    (equivariant : (m ⊗ₘ 𝟙 G.X) ≫ c.action = a.action ≫ m)
    {U : Over S} (x : U ⟶ Z) (g : U ⟶ G.X) :
    nativePointAct a x g ≫ m = nativePointAct c (x ≫ m) g := by
  unfold nativePointAct
  rw [Category.assoc, ← equivariant, ← Category.assoc,
    CartesianMonoidalCategory.lift_map, Category.comp_id]

/-- The actual descended map to the acted-on scheme preserves every point action. -/
theorem QuotientTotalGeometry.pointAction_map (Q : QuotientTotalGeometry action cover D)
    {U : Over S} (x : U ⟶ Q.overBase) (g : U ⟶ G.X) :
    Q.pointAction U x g ≫ Q.map = nativePointAct action (x ≫ Q.map) g := by
  apply actionPointCover_hom_ext Q x
  intro i
  let k := actionPointChartProjection Q x i
  let z := actionPointChartLift Q x i
  have hf := Q.pointAction_factor x g k i z (actionPointChartLift_chart Q x i)
  have hm := nativePointAct_hom (D.obj i).torsor.actionOverBase action
    (D.obj i).map (D.obj i).equivariant z (k ≫ g)
  rw [← Category.assoc, hf, Category.assoc, Q.chartOverBase_map, hm]
  rw [← nativePointAct_natural]
  congr 1
  have hz := congrArg (fun f => f ≫ Q.map) (actionPointChartLift_chart Q x i)
  simpa only [Category.assoc, Q.chartOverBase_map] using hz

/-- The descended actual map to the acted-on scheme is equivariant. -/
theorem QuotientTotalGeometry.map_equivariant (Q : QuotientTotalGeometry action cover D) :
    (Q.map ⊗ₘ 𝟙 G.X) ≫ action.action = Q.actionOverBase.action ≫ Q.map := by
  let x := CartesianMonoidalCategory.fst Q.overBase G.X
  let g := CartesianMonoidalCategory.snd Q.overBase G.X
  have h := Q.pointAction_map x g
  rw [← Q.actionOverBase_points] at h
  have ht : CartesianMonoidalCategory.lift (x ≫ Q.map) g = Q.map ⊗ₘ 𝟙 G.X := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    all_goals rfl
  simpa only [nativePointAct, CartesianMonoidalCategory.lift_fst_snd,
    Category.id_comp, ht, x, g, CartesianMonoidalCategory.lift_fst_snd] using h.symm

/-- The inverse native group composition comparison preserves the actual
projection to the original coefficient-base group. -/
private theorem groupBaseChangeComp_inv_projection {S T U : Scheme.{u}}
    (G : Grp (Over S)) (b : T ⟶ S) (f : U ⟶ T) :
    (groupBaseChangeComp G b f).inv.hom.hom.left ≫
      pullback.fst G.X.hom (f ≫ b) =
    pullback.fst (pullback.snd G.X.hom b) f ≫ pullback.fst G.X.hom b := by
  rw [← groupBaseChangeComp_projection G b f]
  have hid : (groupBaseChangeComp G b f).inv.hom.hom.left ≫
      (groupBaseChangeComp G b f).hom.hom.hom.left = 𝟙 _ :=
    congrArg (fun z => z.hom.hom.left) (groupBaseChangeComp G b f).inv_hom_id
  rw [← Category.assoc, ← Category.assoc, hid, Category.id_comp]

/-- The actual acting group on a pulled-back chart, compared with its
original local acting group using the original equality of base maps. -/
private def chartGroupComparison {S T U : Scheme.{u}} (G : Grp (Over S))
    (b : T ⟶ S) (f : U ⟶ T) (c : U ⟶ S) (equal : f ≫ b = c) :
    groupBaseChange (groupBaseChange G b) f ≅ groupBaseChange G c :=
  (groupBaseChangeComp G b f).symm ≪≫ eqToIso (congrArg (groupBaseChange G) equal)

/-- Actual native pullback action values, projected to the original total,
are the original coefficient-base action values. -/
private theorem nativeBaseChange_projection_points {S T U : Scheme.{u}}
    (G : Grp (Over S)) (b : T ⟶ S) (P : Over T)
    (a : RightSchemeAction (groupBaseChange G b) P) (f : U ⟶ T)
    (V : Over U) (x : V ⟶ schemeOverBaseChange P f)
    (g : V ⟶ (groupBaseChange (groupBaseChange G b) f).X) :
    (nativePointAct (a.baseChange f) x g).left ≫ pullback.fst P.hom f =
    (nativePointAct (actionOverOriginalBase b G P a)
      ((Over.map b).map (schemeOverBaseChangePoints P f V x))
      (groupBaseChangePoints G b ((Over.map f).obj V)
        (groupBaseChangePoints (groupBaseChange G b) f V g))).left := by
  have hn := congrArg (fun z => z.left) (a.baseChange_points f V x g)
  have hp : schemeOverBaseChangePoints (groupBaseChange G b).X f V g =
      groupBaseChangePoints (groupBaseChange G b) f V g := by
    apply Over.OverMorphism.ext
    rfl
  rw [hp] at hn
  have ho := congrArg (fun z => z.left)
    (actionOverOriginalBase_points b G P a ((Over.map f).obj V)
      (schemeOverBaseChangePoints P f V x)
      (groupBaseChangePoints (groupBaseChange G b) f V g))
  exact hn.trans ho.symm

/-- A geometrically pulled-back chart with original-group equivariance
compares the actual native actions, including the native acting-group comparison. -/
private def nativeChartIso {S T U : Scheme.{u}} (G : Grp (Over S))
    (b : T ⟶ S) (f : U ⟶ T) (c : U ⟶ S) (equal : f ≫ b = c)
    (P : Over T) (a : RightSchemeAction (groupBaseChange G b) P)
    (L : RightTorsor G (Over.mk c))
    (chart : L.totalOverBase ⟶ (Over.map b).obj P)
    (square : IsPullback chart.left L.total.hom P.hom f)
    (equivariant : (chart ⊗ₘ 𝟙 G.X) ≫ (actionOverOriginalBase b G P a).action =
      L.actionOverBase.action ≫ chart) :
    EquivariantIso (a.baseChange f)
      (L.action.restrict (chartGroupComparison G b f c equal).hom) := by
  subst c
  simp only [chartGroupComparison, eqToIso_refl, Iso.trans_refl, Iso.symm_hom]
  let e : schemeOverBaseChange P f ≅ L.total :=
    Over.isoMk square.isoPullback.symm square.isoPullback_inv_snd
  have points (V : Over U) (x : V ⟶ schemeOverBaseChange P f)
      (g : V ⟶ (groupBaseChange (groupBaseChange G b) f).X) :
      nativePointAct (a.baseChange f) x g ≫ e.hom =
        nativePointAct (L.action.restrict (groupBaseChangeComp G b f).inv) (x ≫ e.hom) g := by
    let W := (Over.map (f ≫ b)).obj V
    let W' := (Over.map b).obj ((Over.map f).obj V)
    let r : W ⟶ W' := Over.homMk (𝟙 V.left) (by
      change (𝟙 V.left) ≫ ((V.hom ≫ f) ≫ b) = V.hom ≫ (f ≫ b)
      rw [Category.id_comp, Category.assoc])
    let z : W ⟶ L.totalOverBase := (Over.map (f ≫ b)).map (x ≫ e.hom)
    let h : W ⟶ G.X := groupBaseChangePoints G (f ≫ b) V
      (g ≫ (groupBaseChangeComp G b f).inv.hom.hom)
    let x' : W' ⟶ (Over.map b).obj P :=
      (Over.map b).map (schemeOverBaseChangePoints P f V x)
    let g' : W' ⟶ G.X := groupBaseChangePoints G b ((Over.map f).obj V)
      (groupBaseChangePoints (groupBaseChange G b) f V g)
    have hx : z ≫ chart = r ≫ x' := by
      apply Over.OverMorphism.ext
      change (x.left ≫ square.isoPullback.inv) ≫ chart.left =
        (𝟙 V.left) ≫ (x.left ≫ pullback.fst P.hom f)
      rw [Category.assoc, square.isoPullback_inv_fst, Category.id_comp]
    have hg : h = r ≫ g' := by
      apply Over.OverMorphism.ext
      change (g.left ≫ (groupBaseChangeComp G b f).inv.hom.hom.left) ≫
          pullback.fst G.X.hom (f ≫ b) =
        (𝟙 V.left) ≫ ((g.left ≫ pullback.fst (groupBaseChange G b).X.hom f) ≫
          pullback.fst G.X.hom b)
      rw [Category.id_comp, Category.assoc, groupBaseChangeComp_inv_projection,
        ← Category.assoc]
      rfl
    have hh := nativePointAct_hom L.actionOverBase (actionOverOriginalBase b G P a)
      chart equivariant z h
    have hr : nativePointAct (actionOverOriginalBase b G P a) (z ≫ chart) h =
        r ≫ nativePointAct (actionOverOriginalBase b G P a) x' g' := by
      rw [hx, hg, nativePointAct_natural]
    have hhleft := congrArg (fun m => m.left) (hh.trans hr)
    change (nativePointAct L.actionOverBase z h).left ≫ chart.left =
      (𝟙 V.left) ≫ (nativePointAct (actionOverOriginalBase b G P a) x' g').left at hhleft
    rw [Category.id_comp] at hhleft
    have ho := congrArg (fun m => m.left)
      (L.actionOverBase_points V (x ≫ e.hom)
        (g ≫ (groupBaseChangeComp G b f).inv.hom.hom))
    change (nativePointAct L.actionOverBase z h).left =
      (nativePointAct L.action (x ≫ e.hom)
        (g ≫ (groupBaseChangeComp G b f).inv.hom.hom)).left at ho
    apply Over.OverMorphism.ext
    apply square.hom_ext
    · change ((nativePointAct (a.baseChange f) x g).left ≫ square.isoPullback.inv) ≫
        chart.left = _
      rw [Category.assoc, square.isoPullback_inv_fst]
      rw [nativeBaseChange_projection_points]
      change (nativePointAct (actionOverOriginalBase b G P a) x' g').left = _
      rw [← hhleft, ho]
      unfold nativePointAct
      rw [RightSchemeAction.restrict_points]
    · exact (nativePointAct (a.baseChange f) x g ≫ e.hom).w.trans
        (nativePointAct (L.action.restrict (groupBaseChangeComp G b f).inv)
          (x ≫ e.hom) g).w.symm
  refine ⟨e, ?_⟩
  let V := schemeOverBaseChange P f ⊗ (groupBaseChange (groupBaseChange G b) f).X
  let x : V ⟶ schemeOverBaseChange P f := CartesianMonoidalCategory.fst _ _
  let g : V ⟶ (groupBaseChange (groupBaseChange G b) f).X := CartesianMonoidalCategory.snd _ _
  have ht : CartesianMonoidalCategory.lift (x ≫ e.hom) g =
      e.hom ⊗ₘ 𝟙 (groupBaseChange (groupBaseChange G b) f).X := by
    simpa only [x, g, Category.comp_id, CartesianMonoidalCategory.lift_fst_snd,
      Category.id_comp] using
      (CartesianMonoidalCategory.lift_map x g e.hom
        (𝟙 (groupBaseChange (groupBaseChange G b) f).X)).symm
  have hp := points V x g
  simpa only [nativePointAct, ht, x, g,
    CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] using hp.symm

/-- Each original total chart identifies the actual native pulled-back
action with its original local action and the actual group comparison. -/
private def QuotientTotalGeometry.localNativeIso (Q : QuotientTotalGeometry action cover D)
    (i : cover.I₀) :
    EquivariantIso (Q.nativeAction.baseChange (cover.f i))
      ((D.obj i).torsor.action.restrict
        (chartGroupComparison G Q.base (cover.f i) (D.obj i).base (Q.base_eq i)).hom) :=
  nativeChartIso G Q.base (cover.f i) (D.obj i).base (Q.base_eq i)
    Q.total Q.nativeAction (D.obj i).torsor (Q.chartOverBase i) (Q.chart_isPullback i)
    (by rw [Q.nativeAction_overBase]; exact Q.chart_equivariant i)

/-- Composing original covering morphisms transports an actual local
trivialization through the native group and pullback comparisons. -/
private def compositeTrivialization {B C E : Scheme.{u}}
    {H : Grp (Over B)} {K : Grp (Over C)} {P : Over B} {R : Over C}
    (a : RightSchemeAction H P) (c : RightSchemeAction K R)
    (f : C ⟶ B) (t : E ⟶ C) (k : groupBaseChange H f ≅ K)
    (e : EquivariantIso (a.baseChange f) (c.restrict k.hom))
    (l : EquivariantIso (c.baseChange t) (regularAction (groupBaseChange K t))) :
    EquivariantIso (a.baseChange (t ≫ f))
      (regularAction (groupBaseChange H (t ≫ f))) := by
  let γ := groupBaseChangeComp H f t
  let kt := (Over.pullback t).mapGrp.mapIso k
  let k' := γ ≪≫ kt
  exact (a.baseChangeComp f t).trans
    (((e.baseChange t).restrict γ.hom).trans
      (((c.baseChangeRestrict k.hom t).restrict γ.hom).trans
        (((c.baseChange t).restrictComp ((Over.pullback t).mapGrp.map k.hom) γ.hom).trans
          ((l.restrict k'.hom).trans (regularActionIso k').symm))))

/-- The native action is locally trivial on the actual composite of
point-selected original charts and their original torsor trivializations. -/
theorem QuotientTotalGeometry.nativeAction_locallyTrivial
    (Q : QuotientTotalGeometry action cover D) :
    ∃ trivializingCover : SchemeDescent.FppfCover.{u,u} T, ∀ i,
      Nonempty (EquivariantIso (Q.nativeAction.baseChange (trivializingCover.f i))
        (regularAction (groupBaseChange (groupBaseChange G Q.base) (trivializingCover.f i)))) := by
  let C := SchemeDescent.fppfPointSubcover cover
  choose E hE using fun i : C.I₀ => (D.obj (cover.idx i)).torsor.locallyTrivial
  refine ⟨C.bind E, ?_⟩
  rintro ⟨i, j⟩
  exact ⟨compositeTrivialization Q.nativeAction (D.obj (cover.idx i)).torsor.action
    (cover.f (cover.idx i)) ((E i).f j)
    (chartGroupComparison G Q.base (cover.f (cover.idx i)) (D.obj (cover.idx i)).base
      (Q.base_eq (cover.idx i)))
    (Q.localNativeIso (cover.idx i)) (Classical.choice (hE i j))⟩

/-- The quotient object on the actual geometrically descended total. Its
base, total space, and equivariant map are the original geometric constructions. -/
def QuotientTotalGeometry.globalObject (Q : QuotientTotalGeometry action cover D) :
    QuotientObject action T where
  base := Q.base
  torsor := {
    total := Q.total
    action := Q.nativeAction
    locallyTrivial := Q.nativeAction_locallyTrivial }
  map := Q.map
  equivariant := by
    rw [RightTorsor.actionOverBase_action]
    change (Q.map ⊗ₘ 𝟙 G.X) ≫ action.action =
      (actionOverOriginalBase Q.base G Q.total Q.nativeAction).action ≫ Q.map
    rw [Q.nativeAction_overBase]
    exact Q.map_equivariant

/-- The descended quotient retains the original geometric base map. -/
@[simp] theorem QuotientTotalGeometry.globalObject_base
    (Q : QuotientTotalGeometry action cover D) : Q.globalObject.base = Q.base := rfl

/-- The descended quotient retains the original actual total space over the test scheme. -/
@[simp] theorem QuotientTotalGeometry.globalObject_total
    (Q : QuotientTotalGeometry action cover D) : Q.globalObject.torsor.total = Q.total := rfl

/-- The descended quotient retains the original geometric map to the acted-on scheme. -/
@[simp] theorem QuotientTotalGeometry.globalObject_map
    (Q : QuotientTotalGeometry action cover D) : Q.globalObject.map = Q.map := rfl

/-- The quotient's original-base native action is the actual glued action. -/
theorem QuotientTotalGeometry.globalObject_actionOverBase
    (Q : QuotientTotalGeometry action cover D) :
    Q.globalObject.torsor.actionOverBase.action = Q.actionOverBase.action := by
  rw [RightTorsor.actionOverBase_action]
  exact Q.nativeAction_overBase

/-- The original chart pullback isomorphism, with its actual coefficient-base map. -/
private def QuotientTotalGeometry.localInverseTotalIso
    (Q : QuotientTotalGeometry action cover D) (i : cover.I₀) :
    (D.obj i).torsor.totalOverBase ≅ (Q.globalObject.baseChange (cover.f i)).torsor.totalOverBase :=
  Over.isoMk (Q.chart_isPullback i).isoPullback (by
    change (Q.chart_isPullback i).isoPullback.hom ≫
      (pullback.snd Q.total.hom (cover.f i) ≫ (cover.f i ≫ Q.base)) =
        (D.obj i).torsor.total.hom ≫ (D.obj i).base
    rw [← Category.assoc, (Q.chart_isPullback i).isoPullback_hom_snd, Q.base_eq])

/-- The actual original local quotient maps isomorphically to the
restriction of the descended quotient, through the original chart pullback. -/
private def QuotientTotalGeometry.localInverseArrow
    (Q : QuotientTotalGeometry action cover D) (i : cover.I₀) :
    D.obj i ⟶ Q.globalObject.baseChange (cover.f i) where
  base_eq := (Q.base_eq i).symm
  iso := {
    iso := Q.localInverseTotalIso i
    equivariant := RightTorsor.baseChangeLift_equivariant Q.globalObject.torsor
      (D.obj i).torsor (cover.f i) (Q.localInverseTotalIso i).hom (Q.chartOverBase i)
      (by rw [Q.globalObject_actionOverBase]; exact Q.chart_equivariant i)
      (Q.chart_isPullback i).isoPullback_hom_fst
      (Q.chart_isPullback i).isoPullback_hom_snd }
  overTest := (Q.chart_isPullback i).isoPullback_hom_snd
  preservesMap := by
    apply Over.OverMorphism.ext
    change (Q.chart_isPullback i).isoPullback.hom ≫
      (pullback.fst Q.total.hom (cover.f i) ≫ Q.map.left) = (D.obj i).map.left
    rw [← Category.assoc, (Q.chart_isPullback i).isoPullback_hom_fst, Q.map_local]

/-- Each original quotient chart is the actual restriction of the
constructed quotient object to that original covering member. -/
def QuotientTotalGeometry.localIso (Q : QuotientTotalGeometry action cover D)
    (i : cover.I₀) : Q.globalObject.baseChange (cover.f i) ≅ D.obj i := by
  let f : (D.obj i : QuotientObject action (cover.X i)) ⟶
      Q.globalObject.baseChange (cover.f i) := Q.localInverseArrow i
  letI : IsIso (C := QuotientObject action (cover.X i)) f :=
    (QuotientObject.isGroupoid action (cover.X i)).all_isIso f
  exact (asIso (C := QuotientObject action (cover.X i)) f).symm

/-- The inverse local quotient isomorphism has exactly the original
chart as its actual total-space projection. -/
theorem QuotientTotalGeometry.localIso_inv_fst (Q : QuotientTotalGeometry action cover D)
    (i : cover.I₀) :
    (Q.localIso i).inv.iso.iso.hom.left ≫ pullback.fst Q.total.hom (cover.f i) = Q.chart i := by
  change (Q.chart_isPullback i).isoPullback.hom ≫
    pullback.fst Q.total.hom (cover.f i) = Q.chart i
  exact (Q.chart_isPullback i).isoPullback_hom_fst

/-- The forward local quotient isomorphism recovers the actual pullback
projection after its original chart. -/
theorem QuotientTotalGeometry.localIso_hom_chart (Q : QuotientTotalGeometry action cover D)
    (i : cover.I₀) :
    (Q.localIso i).hom.iso.iso.hom.left ≫ Q.chart i = pullback.fst Q.total.hom (cover.f i) := by
  have hid := congrArg (fun f : Q.globalObject.baseChange (cover.f i) ⟶
      Q.globalObject.baseChange (cover.f i) => f.iso.iso.hom.left) (Q.localIso i).hom_inv_id
  change (Q.localIso i).hom.iso.iso.hom.left ≫ (Q.localIso i).inv.iso.iso.hom.left = 𝟙 _ at hid
  rw [← Q.localIso_inv_fst i, ← Category.assoc, hid, Category.id_comp]

end
end SHIGURE.StackGeometry
