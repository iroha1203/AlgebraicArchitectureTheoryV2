import Formal.SHIGURE.Part2.Schemes.StackAtlasModulePullbackComponents

/-! # Native module readings before substituting chosen atlas pullback schemes -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

/-- The further-test formula is specialized to native quasi-coherent
modules while all schemes, modules and descent isomorphisms remain variables. -/
theorem atlasModuleDescentTestIso_componentBaseChange {S S' : Scheme.{u}}
    {ι : Type u} {X X' : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : quasiCoherentModulesPseudofunctor.obj (.mk (op S))} {D : quasiCoherentModulesPseudofunctor.DescentData f} {E : quasiCoherentModulesPseudofunctor.DescentData g}
    (e : (quasiCoherentModulesPseudofunctor.toDescentData f).obj M ≅ D)
    (e' : (quasiCoherentModulesPseudofunctor.toDescentData g).obj ((quasiCoherentModulesPseudofunctor.map p.op.toLoc).toFunctor.obj M) ≅ E)
    (k : (Pseudofunctor.DescentData.pullFunctor quasiCoherentModulesPseudofunctor (α := id) w).obj D ≅ E)
    (hc : ∀ i, e'.hom.hom i =
      (quasiCoherentModulesPseudofunctor.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
        (quasiCoherentModulesPseudofunctor.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) ≫ k.hom.hom i)
    {Y : Scheme.{u}} (q : Y ⟶ S') (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q) :
    (atlasDescentTestIso quasiCoherentModulesPseudofunctor e' q i a ha).hom =
      (quasiCoherentModulesPseudofunctor.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc).inv.toNatTrans.app M ≫
        (atlasDescentTestIso quasiCoherentModulesPseudofunctor e (q ≫ p) i (a ≫ r i)
          (by rw [Category.assoc, w, ← Category.assoc, ha])).hom ≫
        (quasiCoherentModulesPseudofunctor.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc).hom.toNatTrans.app
          (D.obj i) ≫ (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.map (k.hom.hom i) :=
  atlasDescentTestIso_componentBaseChange quasiCoherentModulesPseudofunctor w e e' k hc q i a ha

/-- Native inverse composition constraints are combined before any of
these ordinary schemes is instantiated by a chosen pullback. -/
theorem atlasModuleLinearConstraint_baseChange {X V W Y : Scheme.{u}}
    (l : V ⟶ X) (h : W ⟶ V) (a : Y ⟶ W) (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) :
    (quasiCoherentModulesPseudofunctor.mapComp' h.op.toLoc a.op.toLoc (a ≫ h).op.toLoc).hom.toNatTrans.app
        ((quasiCoherentModulesPseudofunctor.map l.op.toLoc).toFunctor.obj M) ≫
      (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.map
        ((quasiCoherentModulesPseudofunctor.mapComp' l.op.toLoc h.op.toLoc (h ≫ l).op.toLoc).inv.toNatTrans.app M) ≫
      (quasiCoherentModulesPseudofunctor.mapComp' (h ≫ l).op.toLoc a.op.toLoc ((a ≫ h) ≫ l).op.toLoc
        (congrArg (fun r : Y ⟶ X => r.op.toLoc) (Category.assoc a h l).symm)).inv.toNatTrans.app M =
      (quasiCoherentModulesPseudofunctor.mapComp' l.op.toLoc (a ≫ h).op.toLoc ((a ≫ h) ≫ l).op.toLoc).inv.toNatTrans.app M :=
  atlasLinearConstraint_baseChange l h a M

/-- Evaluating the natural isomorphism associated to a Cat isomorphism gives the component of its
inverse 2-morphism as the inverse map. -/
private theorem atlasCatIso_inv_app {C D : Cat} {F G : C ⟶ D}
    (e : F ≅ G) (M : C) :
    ((Cat.Hom.toNatIso e).app M).inv = e.inv.toNatTrans.app M := rfl

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The linear frame is read by its two original chart components.
This computation is proved before replacing the lifting cover by a limit. -/
theorem linearTestIsoAt_hom (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (s.linearTestIsoAt A q i a ha r hr).hom =
      (s.descendedTestIso A q i a ha).hom ≫
        (quasiCoherentModulesPseudofunctor.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
          (congrArg (fun k : Y ⟶ X => k.op.toLoc) hr)).inv.toNatTrans.app A.module := by
  have hc := atlasCatIso_inv_app
    (quasiCoherentModulesPseudofunctor.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k : Y ⟶ X => k.op.toLoc) hr)) A.module
  have ht : (s.linearTestIsoAt A q i a ha r hr).hom =
      (s.descendedTestIso A q i a ha).hom ≫
        ((Cat.Hom.toNatIso (quasiCoherentModulesPseudofunctor.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
          (congrArg (fun k : Y ⟶ X => k.op.toLoc) hr))).app A.module).inv :=
    Iso.trans_hom _ _
  exact ht.trans (congrArg ((s.descendedTestIso A q i a ha).hom ≫ ·) hc)

/-- The named-composite frame recovers the previous direct atlas frame. -/
theorem linearTestIsoAt_eq_linearTestIso (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    s.linearTestIsoAt A q i a ha (a ≫ s.leg i) rfl = s.linearTestIso A q i a ha := rfl

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
