import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourceTest

/-! # Actual source comparison readouts before linear-frame composition -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Pulling the effective comparison to a chart test gives the original
source counit followed by its genuine datum comparison component. -/
theorem descendedPullbackIso_sourceTest (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y Z : Scheme.{u}} (f : Y ⟶ T.base)
    (q : Z ⟶ Y) (i : s.cover.I₀) (a : Z ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    (quasiCoherentModulesPseudofunctor.map q.op.toLoc).toFunctor.map
      (s.descendedPullbackIso A f).hom ≫
        ((s.pullback f).descendedTestIso A q i a ha).hom =
    (quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc q.op.toLoc
      (q ≫ f).op.toLoc).inv.toNatTrans.app (s.descendedModule A) ≫
      (s.descendedTestIso A (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha])).hom ≫
      (quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i).op.toLoc
        a.op.toLoc (a ≫ s.cover.pullbackHom f i).op.toLoc).hom.toNatTrans.app
          ((quasiCoherentModulesPseudofunctor.map (s.leg i).op.toLoc).toFunctor.obj A.module) ≫
      (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.map
        ((s.moduleDescentPullbackIso A f).hom.hom i) :=
  (s.descendedPullbackIso_test A f q i a ha).trans
    (s.descendedPullbackComparison_test A f q i a ha)

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
