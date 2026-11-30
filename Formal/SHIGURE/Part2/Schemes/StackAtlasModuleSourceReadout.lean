import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourceTest

/-! # Actual source comparison readouts before linear-frame composition -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

/-- Specialize the base-change formula to the effective comparison. Identifying the source chart
map separately avoids reducing the entire composite when specializing to quasi-coherent modules. -/
private theorem sourceTest_of_comparison {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : P.obj (.mk (op S))} {D : P.DescentData f} {E : P.DescentData g}
    (e : (P.toDescentData f).obj M ≅ D)
    (k : (Pseudofunctor.DescentData.pullFunctor P (α := id) w).obj D ≅ E)
    {Y : C} (q : Y ⟶ S') (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q)
    (v : (P.map q.op.toLoc).toFunctor.obj ((P.map p.op.toLoc).toFunctor.obj M) ⟶
      (P.map a.op.toLoc).toFunctor.obj (E.obj i))
    (e' : (P.toDescentData g).obj ((P.map p.op.toLoc).toFunctor.obj M) ≅ E)
    (source : (P.map (q ≫ p).op.toLoc).toFunctor.obj M ⟶
      (P.map (a ≫ r i).op.toLoc).toFunctor.obj (D.obj i))
    (hSource : source = (atlasDescentTestIso P e (q ≫ p) i (a ≫ r i)
      (atlasTestLeg_comp (w i) ha)).hom)
    (hReadout : v = (atlasDescentTestIso P e' q i a ha).hom)
    (hTest : AtlasPullbackTestFormula P w e e' k q i a ha) :
    v =
      (P.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫
        source ≫ (P.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
          (D.obj i) ≫ (P.map a.op.toLoc).toFunctor.map (k.hom.hom i) := by
  subst source
  exact hReadout.trans hTest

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
        ((s.moduleDescentPullbackIso A f).hom.hom i) := by
  refine sourceTest_of_comparison quasiCoherentModulesPseudofunctor (s.cover.pullbackHom_map f)
    (s.descendedModuleComparison A) (s.moduleDescentPullbackIso A f) q i a ha _
    (s.descendedPullbackComparison A f) _ ?_
    (s.descendedPullbackIso_test A f q i a ha)
    (s.descendedPullbackComparison_test A f q i a ha)
  rfl

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
