import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleNativeReadout

/-! # Original atlas inverse constraints in actual source data -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The actual source-datum comparison flattens to the original atlas
composition constraint. It does not change the original source module. -/
theorem moduleDescentPullbackIso_linearConstraint (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y Z : Scheme.{u}} (f : Y ⟶ T.base)
    (i : s.cover.I₀) (a : Z ⟶ (s.cover.pullback₁ f).X i) :
    (quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i).op.toLoc a.op.toLoc
      (a ≫ s.cover.pullbackHom f i).op.toLoc).hom.toNatTrans.app
        ((quasiCoherentModulesPseudofunctor.map (s.leg i).op.toLoc).toFunctor.obj A.module) ≫
      (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.map
        ((s.moduleDescentPullbackIso A f).hom.hom i) ≫
      (quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i ≫ s.leg i).op.toLoc a.op.toLoc
        ((a ≫ s.cover.pullbackHom f i) ≫ s.leg i).op.toLoc
        (congrArg (fun k : Z ⟶ X => k.op.toLoc)
          (Category.assoc a (s.cover.pullbackHom f i) (s.leg i)).symm)).inv.toNatTrans.app A.module =
    (quasiCoherentModulesPseudofunctor.mapComp' (s.leg i).op.toLoc
      (a ≫ s.cover.pullbackHom f i).op.toLoc
      ((a ≫ s.cover.pullbackHom f i) ≫ s.leg i).op.toLoc).inv.toNatTrans.app A.module := by
  have hk := congrArg ((quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.map)
    (s.moduleDescentPullbackIso_hom A f i)
  exact (congrArg
    (fun v =>
      (quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i).op.toLoc a.op.toLoc
        (a ≫ s.cover.pullbackHom f i).op.toLoc).hom.toNatTrans.app
          ((quasiCoherentModulesPseudofunctor.map (s.leg i).op.toLoc).toFunctor.obj A.module) ≫ v ≫
      (quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i ≫ s.leg i).op.toLoc a.op.toLoc
        ((a ≫ s.cover.pullbackHom f i) ≫ s.leg i).op.toLoc
        (congrArg (fun k : Z ⟶ X => k.op.toLoc)
          (Category.assoc a (s.cover.pullbackHom f i) (s.leg i)).symm)).inv.toNatTrans.app A.module)
    hk).trans (atlasModuleLinearConstraint_baseChange (s.leg i) (s.cover.pullbackHom f i) a A.module)

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
