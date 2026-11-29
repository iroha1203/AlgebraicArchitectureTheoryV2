import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleLinearPullback
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransportReadout
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransitionDefinitions

/-! # Original-action readings of actual stack-test comparisons -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

/-- Three compatible frame readings combine to read the composite descended transition. -/
private theorem atlasThreeComparisonReadings {C D : Type*} [Category C] [Category D]
    (H : C ⥤ D) {A B C' E : C} {P K L : D}
    (d : A ≅ B) (e : B ≅ C') (k : C' ≅ E)
    (lE : H.obj E ≅ L) (lC : H.obj C' ≅ K) (lB : H.obj B ≅ K)
    (p : H.obj A ⟶ P) (lS : P ≅ K) (v : K ⟶ L)
    (hk : H.map k.hom ≫ lE.hom = lC.hom ≫ v)
    (he : H.map e.hom ≫ lC.hom = lB.hom)
    (hd : H.map d.hom ≫ lB.hom = p ≫ lS.hom) :
    H.map (d ≪≫ e ≪≫ k).hom ≫ lE.hom = p ≫ lS.hom ≫ v := by
  simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rewrite [hk, ← Category.assoc (H.map e.hom), he,
    ← Category.assoc (H.map d.hom), hd]
  exact Category.assoc _ _ _

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T T' : CoGrothendieck F}

/-- The reverse structural comparison between the two specified original atlas maps. -/
def comparisonAlongCrossAt (s : StackAtlasLocalLifts F x T)
    (t : StackAtlasLocalLifts F x T') (f : T' ⟶ T) [IsIso f.fiber]
    {Y : Scheme.{u}} (q : Y ⟶ T'.base) (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f.base).X i)
    (ha : a ≫ (s.cover.pullback₁ f.base).f i = q)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q)
    (r₁ r₀ : Y ⟶ X) (hr₁ : (a ≫ s.cover.pullbackHom f.base i) ≫ s.leg i = r₁)
    (hr₀ : b ≫ t.leg j = r₀) :
    (F.map r₁.op.toLoc).toFunctor.obj x ≅ (F.map r₀.op.toLoc).toFunctor.obj x :=
  s.comparisonOnTest (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
    (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁ ≪≫
    (stackPullFiberIso f q (q ≫ f.base) rfl).symm ≪≫
    (t.comparisonOnTest q j b hb r₀ hr₀).symm

/-- Every actual test transition is the original atlas-module action
on its genuine structural comparison, even for nonflat test maps. -/
theorem comparisonAlong_linearTestAt (s : StackAtlasLocalLifts F x T)
    (t : StackAtlasLocalLifts F x T') (A : StackAtlasModuleAction F x)
    (f : T' ⟶ T) [IsIso f.fiber] {Y : Scheme.{u}} (q : Y ⟶ T'.base)
    (i : s.cover.I₀) (a : Y ⟶ (s.cover.pullback₁ f.base).X i)
    (ha : a ≫ (s.cover.pullback₁ f.base).f i = q)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q)
    (r₁ r₀ : Y ⟶ X) (hr₁ : (a ≫ s.cover.pullbackHom f.base i) ≫ s.leg i = r₁)
    (hr₀ : b ≫ t.leg j = r₀) :
    (quasiCoherentModulesPseudofunctor.map q.op.toLoc).toFunctor.map
        (s.comparisonAlong t A f).hom ≫
      (t.linearTestIsoAt A q j b hb r₀ hr₀).hom =
    (quasiCoherentModulesPseudofunctor.mapComp' f.base.op.toLoc q.op.toLoc
      (q ≫ f.base).op.toLoc).inv.toNatTrans.app (s.descendedModule A) ≫
      (s.linearTestIsoAt A (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁).hom ≫
      A.hom r₁ r₀ (s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀).hom := by
  let sp := (s.pullback f.base).transport (asIso f.fiber).symm
  have hc : sp.comparisonOnTest q i a ha r₁ ((Category.assoc _ _ _).symm.trans hr₁) ≪≫
      (t.comparisonOnTest q j b hb r₀ hr₀).symm =
        s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀ := by
    dsimp only [sp]
    rewrite [transport_comparisonOnTest, pullback_comparisonOnTest]
    apply Iso.ext
    simp only [comparisonAlongCrossAt, stackPullFiberIso, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.mapIso_inv, Category.assoc]
  have hk := sp.changeLifts_linearTestAt t A q i j a b ha hb r₁ r₀
    ((Category.assoc _ _ _).symm.trans hr₁) hr₀
  have hx := congrArg (fun e => A.hom r₁ r₀ e.hom) hc
  simp only [Iso.trans_hom, Iso.symm_hom] at hx
  rewrite [hx] at hk
  have he := (s.pullback f.base).descendedTransportIso_linearTestAt A
    (asIso f.fiber).symm q i a ha r₁ ((Category.assoc _ _ _).symm.trans hr₁)
  have hd := s.descendedPullbackIso_linearTestAt A f.base q i a ha r₁ hr₁
  refine atlasThreeComparisonReadings (quasiCoherentModulesPseudofunctor.map q.op.toLoc).toFunctor
    (s.descendedPullbackIso A f.base)
    ((s.pullback f.base).descendedTransportIso A (asIso f.fiber).symm)
    (sp.changeLifts t A) (t.linearTestIsoAt A q j b hb r₀ hr₀)
    (sp.linearTestIsoAt A q i a ha r₁ ((Category.assoc _ _ _).symm.trans hr₁))
    ((s.pullback f.base).linearTestIsoAt A q i a ha r₁ ((Category.assoc _ _ _).symm.trans hr₁))
    ((quasiCoherentModulesPseudofunctor.mapComp' f.base.op.toLoc q.op.toLoc
      (q ≫ f.base).op.toLoc).inv.toNatTrans.app (s.descendedModule A))
    (s.linearTestIsoAt A (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
      (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁)
    (A.hom r₁ r₀ (s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀).hom)
    ?_ ?_ ?_
  · exact hk
  · with_reducible exact he
  · exact hd

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
