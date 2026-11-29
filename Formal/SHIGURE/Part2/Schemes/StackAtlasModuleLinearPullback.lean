import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourceReadout
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourceConstraints
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourceFrames
import Formal.SHIGURE.Part2.Schemes.StackAtlasModulePullbackSourceReadout

/-! # Original atlas-source readings of the actual pullback comparison -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Reading the descended pullback on a pulled chart agrees with reading the original source along
the composite test after the inverse pseudofunctor composition constraint. -/
theorem descendedPullbackIso_linearTestAt (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y Z : Scheme.{u}} (f : Y ⟶ T.base)
    (q : Z ⟶ Y) (i : s.cover.I₀) (a : Z ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) (r : Z ⟶ X)
    (hr : (a ≫ s.cover.pullbackHom f i) ≫ s.leg i = r) :
    (quasiCoherentModulesPseudofunctor.map q.op.toLoc).toFunctor.map
        (s.descendedPullbackIso A f).hom ≫
      ((s.pullback f).linearTestIsoAt A q i a ha r
        ((Category.assoc _ _ _).symm.trans hr)).hom =
    (quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc q.op.toLoc (q ≫ f).op.toLoc).inv.toNatTrans.app
        (s.descendedModule A) ≫
      (s.linearTestIsoAt A (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha]) r hr).hom := by
  subst r
  exact atlasLinearReadoutFromComponents
    ((quasiCoherentModulesPseudofunctor.map q.op.toLoc).toFunctor.map (s.descendedPullbackIso A f).hom)
    ((quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc q.op.toLoc (q ≫ f).op.toLoc).inv.toNatTrans.app
      (s.descendedModule A))
    (((s.pullback f).linearTestIsoAt A q i a ha
      ((a ≫ s.cover.pullbackHom f i) ≫ s.leg i) ((Category.assoc _ _ _).symm.trans rfl)).hom)
    ((s.linearTestIsoAt A (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
      (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha])
      ((a ≫ s.cover.pullbackHom f i) ≫ s.leg i) rfl).hom)
    (((s.pullback f).descendedTestIso A q i a ha).hom)
    ((quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i ≫ s.leg i).op.toLoc a.op.toLoc
      ((a ≫ s.cover.pullbackHom f i) ≫ s.leg i).op.toLoc
      (congrArg (fun k : Z ⟶ X => k.op.toLoc)
        ((Category.assoc a (s.cover.pullbackHom f i) (s.leg i)).symm.trans rfl))).inv.toNatTrans.app A.module)
    ((s.descendedTestIso A (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
      (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha])).hom)
    ((quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i).op.toLoc a.op.toLoc
      (a ≫ s.cover.pullbackHom f i).op.toLoc).hom.toNatTrans.app
        ((quasiCoherentModulesPseudofunctor.map (s.leg i).op.toLoc).toFunctor.obj A.module))
    ((quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.map ((s.moduleDescentPullbackIso A f).hom.hom i))
    ((quasiCoherentModulesPseudofunctor.mapComp' (s.leg i).op.toLoc (a ≫ s.cover.pullbackHom f i).op.toLoc
      ((a ≫ s.cover.pullbackHom f i) ≫ s.leg i).op.toLoc).inv.toNatTrans.app A.module)
    (s.pulledLinearTestIsoAt_hom A f q i a ha _ rfl)
    (s.sourceLinearTestIsoAt_hom A f q i a ha _ rfl)
    (s.descendedPullbackIso_sourceTest A f q i a ha)
    (s.moduleDescentPullbackIso_linearConstraint A f i a)

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
