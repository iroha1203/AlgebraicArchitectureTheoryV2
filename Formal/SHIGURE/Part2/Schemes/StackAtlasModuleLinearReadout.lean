import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleReadout
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleMaps

/-! # Original atlas-module readings of effective pullback comparisons -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u
/-- The scheme-indexed pseudofunctor of quasi-coherent module sheaves supplies the descent and
pullback comparisons below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Pseudofunctor associativity cancels the nested composition constraints and identifies the
direct inverse comparison along the composite chart leg. -/
theorem atlasLinearConstraint_baseChange {P : StackGeometry.SchemePF.{u}}
    {X V W Y : Scheme.{u}} (l : V ⟶ X) (h : W ⟶ V) (a : Y ⟶ W)
    (M : P.obj (.mk (op X))) :
    (P.mapComp' h.op.toLoc a.op.toLoc (a ≫ h).op.toLoc).hom.toNatTrans.app
        ((P.map l.op.toLoc).toFunctor.obj M) ≫
      (P.map a.op.toLoc).toFunctor.map
        ((P.mapComp' l.op.toLoc h.op.toLoc (h ≫ l).op.toLoc).inv.toNatTrans.app M) ≫
      (P.mapComp' (h ≫ l).op.toLoc a.op.toLoc ((a ≫ h) ≫ l).op.toLoc
        (congrArg (fun r => r.op.toLoc) (Category.assoc a h l).symm)).inv.toNatTrans.app M =
      (P.mapComp' l.op.toLoc (a ≫ h).op.toLoc ((a ≫ h) ≫ l).op.toLoc).inv.toNatTrans.app M := by
  have hc := P.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app
    l.op.toLoc h.op.toLoc a.op.toLoc (h ≫ l).op.toLoc (a ≫ h).op.toLoc
    ((a ≫ h) ≫ l).op.toLoc rfl rfl
    (congrArg (fun r => r.op.toLoc) (Category.assoc a h l).symm) M
  rw [hc]
  simp only [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]

/-- A module map commuting with the descent comparison on covering charts also commutes with each
test readout through a chart. -/
theorem atlasDescentMap_test {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M N : P.obj (.mk (op S))} {D E : P.DescentData f}
    (eM : (P.toDescentData f).obj M ≅ D) (eN : (P.toDescentData f).obj N ≅ E)
    (m : M ⟶ N) (k : D ⟶ E)
    (hm : ∀ i, (P.map (f i).op.toLoc).toFunctor.map m ≫ eN.hom.hom i =
      eM.hom.hom i ≫ k.hom i) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (P.map q.op.toLoc).toFunctor.map m ≫ (atlasDescentTestIso P eN q i a ha).hom =
      (atlasDescentTestIso P eM q i a ha).hom ≫ (P.map a.op.toLoc).toFunctor.map (k.hom i) := by
  rw [atlasDescentTestIso_hom, atlasDescentTestIso_hom]
  rw [← Category.assoc, (P.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.naturality m]
  rw [Category.assoc]
  change (P.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc _).hom.toNatTrans.app M ≫
      (P.map a.op.toLoc).toFunctor.map ((P.map (f i).op.toLoc).toFunctor.map m) ≫
        (P.map a.op.toLoc).toFunctor.map (eN.hom.hom i) = _
  rw [← CategoryTheory.Functor.map_comp, hm i, CategoryTheory.Functor.map_comp,
    Category.assoc]

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Read the full source at any specified composite atlas map. -/
def linearTestIsoAt (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (Q.map q.op.toLoc).toFunctor.obj (s.descendedModule A) ≅
      (Q.map r.op.toLoc).toFunctor.obj A.module :=
  s.descendedTestIso A q i a ha ≪≫
    ((Cat.Hom.toNatIso (Q.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hr))).app A.module).symm

/-- The original action determines the comparison for any identified atlas maps. -/
theorem changeLifts_linearTestAt (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q)
    (r v : Y ⟶ X) (hr : a ≫ s.leg i = r) (hv : b ≫ t.leg j = v) :
    (Q.map q.op.toLoc).toFunctor.map (s.changeLifts t A).hom ≫
        (t.linearTestIsoAt A q j b hb v hv).hom =
      (s.linearTestIsoAt A q i a ha r hr).hom ≫
        A.hom r v ((s.comparisonOnTest q i a ha r hr).hom ≫
          (t.comparisonOnTest q j b hb v hv).inv) := by
  subst r
  subst v
  exact s.changeLifts_linearTest t A q i j a b ha hb

/-- Atlas readings with the same actual chart map are equal. -/
theorem linearTestIsoAt_congr (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a b : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hra : a ≫ s.leg i = r) (hrb : b ≫ s.leg i = r) (hab : a = b) :
    s.linearTestIsoAt A q i a ha r hra = s.linearTestIsoAt A q i b hb r hrb := by
  cases hab
  rfl

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
