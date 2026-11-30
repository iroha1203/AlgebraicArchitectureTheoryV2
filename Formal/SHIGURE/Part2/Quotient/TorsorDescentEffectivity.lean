import Formal.SHIGURE.Part2.Quotient.TorsorObjectGluing

/-! # Ordinary effective descent of actual quotient geometry

The local quotient isomorphisms retain their original total-space charts.
Their overlap equation constructs the ordinary descent counit. Fully
faithful refinement then transports that counit to the original family.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u v


/-- A fully faithful change of covering family reflects an effective
ordinary descent datum along its actual comparison isomorphism. -/
private def effectiveIsoOfFullyFaithfulRefinement
    {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I K : Type*} {U : I → C} {V : K → C}
    (f : ∀ i, U i ⟶ T) (g : ∀ k, V k ⟶ T)
    (H : F.DescentData f ⥤ F.DescentData g) (ff : H.FullyFaithful)
    (comparison : F.toDescentData f ⋙ H ≅ F.toDescentData g)
    (M : F.obj (.mk (op T))) (D : F.DescentData f)
    (e : (F.toDescentData g).obj M ≅ H.obj D) :
    (F.toDescentData f).obj M ≅ D :=
  ff.preimageIso (comparison.app M ≪≫ e)

/-- The identity-base refinement comparison is constructed over an
arbitrary pseudofunctor before the quotient geometry is specialized. -/
private def identityRefinementComparison
    {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I K : Type*} {U : I → C} {V : K → C}
    {f : ∀ i, U i ⟶ T} {g : ∀ k, V k ⟶ T}
    {α : K → I} {p : ∀ k, V k ⟶ U (α k)}
    (w : ∀ k, p k ≫ f (α k) = g k ≫ 𝟙 T) :
    F.toDescentData f ⋙ Pseudofunctor.DescentData.pullFunctor F w ≅
      F.toDescentData g :=
  Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F w ≪≫
    Functor.isoWhiskerRight (Cat.Hom.toNatIso (F.mapId _)) _ ≪≫ Functor.leftUnitor _


/-- Two projections compatible with the comparison to the same test map are intertwined by the
 canonical descent transition. -/
private theorem genericComparisonTransition_projection
    {B C : Type*} [Category B] [Category C]
    (F : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat)
    {T U : B} {I : Type*} {V : I → B} (f : ∀ i, V i ⟶ T)
    (M : F.obj (.mk (op T))) (J : F.obj (.mk (op U)) ⥤ C)
    (q : U ⟶ T) {i j : I} (p : U ⟶ V i) (r : U ⟶ V j)
    (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    (opi : (f i).op.toLoc ≫ p.op.toLoc = q.op.toLoc)
    (opj : (f j).op.toLoc ≫ r.op.toLoc = q.op.toLoc)
    {Z : C}
    (ai : J.obj ((F.map p.op.toLoc).toFunctor.obj ((F.map (f i).op.toLoc).toFunctor.obj M)) ⟶ Z)
    (aj : J.obj ((F.map r.op.toLoc).toFunctor.obj ((F.map (f j).op.toLoc).toFunctor.obj M)) ⟶ Z)
    (aq : J.obj ((F.map q.op.toLoc).toFunctor.obj M) ⟶ Z)
    (hi : J.map ((F.mapComp' (f i).op.toLoc p.op.toLoc q.op.toLoc opi).inv.toNatTrans.app M) ≫ aq = ai)
    (hj : J.map ((F.mapComp' (f j).op.toLoc r.op.toLoc q.op.toLoc opj).hom.toNatTrans.app M) ≫ aj = aq) :
    J.map (((F.toDescentData f).obj M).hom q p r hp hr) ≫ aj = ai := by
  change J.map (_ ≫ _) ≫ aj = ai
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hj, hi]

/-- Forget the equivariant coefficient map and action, retaining the torsor total scheme and its
 original structural map to the base. -/
private def quotientOriginalTotalFunctor
    {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (U : Scheme.{u}) :
    QuotientObject action U ⥤ Over S where
  obj P := P.torsor.totalOverBase
  map e := e.iso.iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical comparison's overlap retains the original actual
torsor projection after either factorization of a test map. -/
private theorem quotientComparisonTransition_projection
    {S T U : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action T)
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (q : U ⟶ T) {i j : cover.I₀} (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    ((((quotientPseudofunctor action).toDescentData cover.f).obj P).hom q p r hp hr).iso.iso.hom ≫
        (P.torsor.baseChange (cover.f j)).baseChangeProjection r ≫
        P.torsor.baseChangeProjection (cover.f j) =
      (P.torsor.baseChange (cover.f i)).baseChangeProjection p ≫
        P.torsor.baseChangeProjection (cover.f i) := by
  subst q
  let q := p ≫ cover.f i
  have opi : (cover.f i).op.toLoc ≫ p.op.toLoc = q.op.toLoc := by
    simpa only [← Quiver.Hom.comp_toLoc, ← op_comp] using
      congrArg (fun z => z.op.toLoc) (show p ≫ cover.f i = q from rfl)
  have opj : (cover.f j).op.toLoc ≫ r.op.toLoc = q.op.toLoc := by
    simpa only [← Quiver.Hom.comp_toLoc, ← op_comp] using
      congrArg (fun z => z.op.toLoc) hr
  exact genericComparisonTransition_projection (quotientPseudofunctor action) cover.f P
    (quotientOriginalTotalFunctor action U) q (i := i) (j := j) p r rfl hr opi opj
    (Z := P.torsor.totalOverBase)
    ((P.torsor.baseChange (cover.f i)).baseChangeProjection p ≫
      P.torsor.baseChangeProjection (cover.f i))
    ((P.torsor.baseChange (cover.f j)).baseChangeProjection r ≫
      P.torsor.baseChangeProjection (cover.f j))
    (P.torsor.baseChangeProjection q)
    (quotientMapComp'_inv_projection P (cover.f i) p q rfl opi)
    (quotientMapComp'_hom_projection P (cover.f j) r q hr opj)

/-- Turns agreement of the local quotient isomorphisms on every common refinement into the
commutativity field of a descent morphism. -/
private theorem quotientLocalIso_comm
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (P : QuotientObject action T)
    (e : ∀ i, P.baseChange (cover.f i) ≅ D.obj i)
    (overlap : ∀ {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
      (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (D.hom q p r hp hr).iso.iso.hom.left ≫
          pullback.fst (D.obj j).torsor.total.hom r ≫ (e j).inv.iso.iso.hom.left ≫
            pullback.fst P.torsor.total.hom (cover.f j) =
        pullback.fst (D.obj i).torsor.total.hom p ≫ (e i).inv.iso.iso.hom.left ≫
          pullback.fst P.torsor.total.hom (cover.f i))
    {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀} (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (e i).inv.baseChange p ≫ (((quotientPseudofunctor action).toDescentData cover.f).obj P).hom q p r hp hr =
      D.hom q p r hp hr ≫ (e j).inv.baseChange r := by
  let C := ((quotientPseudofunctor action).toDescentData cover.f).obj P
  let l := ((e i).inv.baseChange p) ≫ C.hom q p r hp hr
  let k := (D.hom q p r hp hr) ≫ ((e j).inv.baseChange r)
  change l = k
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  let s := (IsPullback.of_hasPullback (P.baseChange (cover.f j)).torsor.total.hom r).paste_horiz
    (IsPullback.of_hasPullback P.torsor.total.hom (cover.f j))
  apply s.hom_ext
  · have hc := congrArg (fun t => t.left)
      (quotientComparisonTransition_projection P cover q p r hp hr)
    change (C.hom q p r hp hr).iso.iso.hom.left ≫
        pullback.fst (P.baseChange (cover.f j)).torsor.total.hom r ≫
          pullback.fst P.torsor.total.hom (cover.f j) =
      pullback.fst (P.baseChange (cover.f i)).torsor.total.hom p ≫
        pullback.fst P.torsor.total.hom (cover.f i) at hc
    have hi := congrArg (fun t => t ≫ pullback.fst P.torsor.total.hom (cover.f i))
      ((e i).inv.baseChange_fst p)
    have hj := congrArg (fun t => t ≫ pullback.fst P.torsor.total.hom (cover.f j))
      ((e j).inv.baseChange_fst r)
    simp only [Category.assoc] at hi hj
    change (((e i).inv.baseChange p).iso.iso.hom.left ≫
        (C.hom q p r hp hr).iso.iso.hom.left) ≫
          (pullback.fst (P.baseChange (cover.f j)).torsor.total.hom r ≫
            pullback.fst P.torsor.total.hom (cover.f j)) =
      ((D.hom q p r hp hr).iso.iso.hom.left ≫
        ((e j).inv.baseChange r).iso.iso.hom.left) ≫
          (pullback.fst (P.baseChange (cover.f j)).torsor.total.hom r ≫
            pullback.fst P.torsor.total.hom (cover.f j))
    simp only [Category.assoc]
    rw [hc, hi, hj]
    exact (overlap q p r hp hr).symm
  · have hl : l.iso.iso.hom.left ≫
        pullback.snd (P.baseChange (cover.f j)).torsor.total.hom r =
      ((D.obj i).baseChange p).torsor.total.hom := l.overTest
    have hk : k.iso.iso.hom.left ≫
        pullback.snd (P.baseChange (cover.f j)).torsor.total.hom r =
      ((D.obj i).baseChange p).torsor.total.hom := k.overTest
    exact hl.trans hk.symm

/-- The inverse chart maps define a descent isomorphism when they commute on all tests. -/
private def descentIsoFromInverseCharts {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I : Type*} {V : I → C} {f : ∀ i, V i ⟶ T}
    (A D : F.DescentData f) (e : ∀ i, A.obj i ≅ D.obj i)
    (comm : ∀ {U : C} (q : U ⟶ T) {i j : I} (p : U ⟶ V i) (r : U ⟶ V j)
      (hp : p ≫ f i = q) (hr : r ≫ f j = q),
      (F.map p.op.toLoc).toFunctor.map (e i).inv ≫ A.hom q p r hp hr =
        D.hom q p r hp hr ≫ (F.map r.op.toLoc).toFunctor.map (e j).inv) : A ≅ D :=
  (Pseudofunctor.DescentData.isoMk (fun i => (e i).symm)
    (fun {_} q {_ _} p r hp hr => comm q p r hp hr)).symm

/-- Actual local quotient isomorphisms with their original geometric
overlap equation assemble into the ordinary effective descent counit. -/
def quotientDescentIsoOfLocalQuotientIsos
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (P : QuotientObject action T)
    (e : ∀ i, P.baseChange (cover.f i) ≅ D.obj i)
    (overlap : ∀ {U : Scheme.{u}} (q : U ⟶ T) {i j : cover.I₀}
      (p : U ⟶ cover.X i) (r : U ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (D.hom q p r hp hr).iso.iso.hom.left ≫
          pullback.fst (D.obj j).torsor.total.hom r ≫ (e j).inv.iso.iso.hom.left ≫
            pullback.fst P.torsor.total.hom (cover.f j) =
        pullback.fst (D.obj i).torsor.total.hom p ≫ (e i).inv.iso.iso.hom.left ≫
          pullback.fst P.torsor.total.hom (cover.f i)) :
    ((quotientPseudofunctor action).toDescentData cover.f).obj P ≅ D := by
  exact descentIsoFromInverseCharts (quotientPseudofunctor action)
    (((quotientPseudofunctor action).toDescentData cover.f).obj P) D e
    (fun {_} q {_ _} p r hp hr => quotientLocalIso_comm cover D P e overlap q p r hp hr)

end

end SHIGURE.StackGeometry
