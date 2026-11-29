import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleNativeReadout

/-! # Actual linear-frame components for original-source pullback -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The frame on the actual pulled cover keeps its two original components. -/
theorem pulledLinearTestIsoAt_hom (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y Z : Scheme.{u}} (f : Y ⟶ T.base)
    (q : Z ⟶ Y) (i : s.cover.I₀) (a : Z ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) (r : Z ⟶ X)
    (hr : (a ≫ s.cover.pullbackHom f i) ≫ s.leg i = r) :
    ((s.pullback f).linearTestIsoAt A q i a ha r ((Category.assoc _ _ _).symm.trans hr)).hom =
      ((s.pullback f).descendedTestIso A q i a ha).hom ≫
        (quasiCoherentModulesPseudofunctor.mapComp' (s.cover.pullbackHom f i ≫ s.leg i).op.toLoc
          a.op.toLoc r.op.toLoc (congrArg (fun k : Z ⟶ X => k.op.toLoc)
            ((Category.assoc a (s.cover.pullbackHom f i) (s.leg i)).symm.trans hr))).inv.toNatTrans.app A.module :=
  (s.pullback f).linearTestIsoAt_hom A q i a ha r ((Category.assoc _ _ _).symm.trans hr)

/-- The original frame is read at the same named atlas map. -/
theorem sourceLinearTestIsoAt_hom (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y Z : Scheme.{u}} (f : Y ⟶ T.base)
    (q : Z ⟶ Y) (i : s.cover.I₀) (a : Z ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) (r : Z ⟶ X)
    (hr : (a ≫ s.cover.pullbackHom f i) ≫ s.leg i = r) :
    (s.linearTestIsoAt A (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
      (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha]) r hr).hom =
      (s.descendedTestIso A (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha])).hom ≫
        (quasiCoherentModulesPseudofunctor.mapComp' (s.leg i).op.toLoc
          (a ≫ s.cover.pullbackHom f i).op.toLoc r.op.toLoc
          (congrArg (fun k : Z ⟶ X => k.op.toLoc) hr)).inv.toNatTrans.app A.module :=
  s.linearTestIsoAt_hom A (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
    (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha]) r hr

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
