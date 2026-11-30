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

/-- Reading a dependent family at identified chart legs preserves its value.
The proof specifying the composite is unique at each leg. -/
private theorem chartConstraint_congr {I : Type*} {H : I → Prop}
    {B : I → Sort*} (value : (i : I) → H i → B i)
    {i j : I} (e : i = j) (hi : H i) (hj : H j) :
    HEq (value i hi) (value j hj) := by
  cases e
  rfl

/-- Identify the final composition constraint separately from the chart readout. -/
private theorem chart_frame_of_constraint_eq {C : Type*} [Category C] {X Y Z : C}
    {m : X ⟶ Z} {chart : X ⟶ Y} {constraint named : Y ⟶ Z}
    (h : m = chart ≫ constraint) (hc : constraint = named) : m = chart ≫ named := hc ▸ h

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
  chart_frame_of_constraint_eq
    ((s.pullback f).linearTestIsoAt_hom A q i a ha r ((Category.assoc _ _ _).symm.trans hr))
    (eq_of_heq (chartConstraint_congr
      (H := fun l => a ≫ l = r)
      (B := fun l => (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.obj
        ((quasiCoherentModulesPseudofunctor.map l.op.toLoc).toFunctor.obj A.module) ⟶
          (quasiCoherentModulesPseudofunctor.map r.op.toLoc).toFunctor.obj A.module)
      (fun l hl => (quasiCoherentModulesPseudofunctor.mapComp' l.op.toLoc a.op.toLoc
        r.op.toLoc (congrArg (fun k : Z ⟶ X => k.op.toLoc) hl)).inv.toNatTrans.app A.module)
      (i := (s.pullback f).leg i) (j := s.cover.pullbackHom f i ≫ s.leg i) rfl
      ((Category.assoc _ _ _).symm.trans hr) ((Category.assoc _ _ _).symm.trans hr)))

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
