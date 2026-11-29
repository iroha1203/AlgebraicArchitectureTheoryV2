import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransitionReadout
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleFunctorTools

/-! # Actual structural fibers of source comparisons on common chart tests -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T T' : CoGrothendieck F}

/-- On a pulled cover component, the structural source arrow reads the inverse original
cross-chart action. -/
theorem comparisonAlongArrow_pulledTest (s : StackAtlasLocalLifts F x T)
    (t : StackAtlasLocalLifts F x T') (A : StackAtlasModuleAction F x)
    (f : T' ⟶ T) [IsIso f.fiber] {Y : Scheme.{u}} (q : Y ⟶ T'.base)
    (i : s.cover.I₀) (a : Y ⟶ (s.cover.pullback₁ f.base).X i)
    (ha : a ≫ (s.cover.pullback₁ f.base).f i = q)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q)
    (r₁ r₀ : Y ⟶ X) (hr₁ : (a ≫ s.cover.pullbackHom f.base i) ≫ s.leg i = r₁)
    (hr₀ : b ≫ t.leg j = r₀) :
    stackPullFiber (s.comparisonAlongArrow t A f) q (q ≫ f.base) rfl ≫
      (s.linearTestIsoAt A (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁).hom =
      (t.linearTestIsoAt A q j b hb r₀ hr₀).hom ≫
        A.hom r₀ r₁ (s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀).inv :=
  atlasInverseLinearReading
    ((quasiCoherentModulesPseudofunctor.map q.op.toLoc).toFunctor.mapIso (s.comparisonAlong t A f))
    (((Cat.Hom.toNatIso (quasiCoherentModulesPseudofunctor.mapComp' f.base.op.toLoc q.op.toLoc
      (q ≫ f.base).op.toLoc)).app (s.descendedModule A)).symm)
    (t.linearTestIsoAt A q j b hb r₀ hr₀)
    (s.linearTestIsoAt A (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
      (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁)
    (A.iso r₁ r₀ (s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀))
    (s.comparisonAlong_linearTestAt t A f q i a ha j b hb r₁ r₀ hr₁ hr₀)

/-- A structural source arrow reads the original action on any common
ordinary scheme with explicit atlas charts. -/
theorem comparisonAlongArrow_linearTest (s : StackAtlasLocalLifts F x T)
    (t : StackAtlasLocalLifts F x T') (A : StackAtlasModuleAction F x)
    (f : T' ⟶ T) [IsIso f.fiber] {Y : Scheme.{u}}
    (q₀ : Y ⟶ T'.base) (q₁ : Y ⟶ T.base) (hf : q₀ ≫ f.base = q₁)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q₁)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q₀)
    (r₀ r₁ : Y ⟶ X) (hr₀ : b ≫ t.leg j = r₀) (hr₁ : a ≫ s.leg i = r₁) :
    stackPullFiber (s.comparisonAlongArrow t A f) q₀ q₁ hf ≫
      (s.linearTestIsoAt A q₁ i a ha r₁ hr₁).hom =
    (t.linearTestIsoAt A q₀ j b hb r₀ hr₀).hom ≫
      A.hom r₀ r₁ (s.structuralAlongIso t f q₀ q₁ hf i a ha j b hb r₀ r₁ hr₀ hr₁).hom := by
  subst q₁
  let ap : Y ⟶ (s.cover.pullback₁ f.base).X i := pullback.lift q₀ a ha.symm
  have hap : ap ≫ (s.cover.pullback₁ f.base).f i = q₀ := pullback.lift_fst _ _ _
  have hpa : ap ≫ s.cover.pullbackHom f.base i = a := pullback.lift_snd _ _ _
  have hrp : (ap ≫ s.cover.pullbackHom f.base i) ≫ s.leg i = r₁ :=
    (congrArg (· ≫ s.leg i) hpa).trans hr₁
  have h := s.comparisonAlongArrow_pulledTest t A f q₀ i ap hap j b hb r₁ r₀ hrp hr₀
  have hl := s.linearTestIsoAt_congr A (q₀ ≫ f.base) i
    (ap ≫ s.cover.pullbackHom f.base i) a
    (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, hap])
    ha r₁ hrp hr₁ hpa
  have hβ := s.comparisonOnTest_congr (q₀ ≫ f.base) i
    (ap ≫ s.cover.pullbackHom f.base i) a
    (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, hap])
    ha r₁ hrp hr₁ hpa
  have hc : (s.comparisonAlongCrossAt t f q₀ i ap hap j b hb r₁ r₀ hrp hr₀).inv =
      (s.structuralAlongIso t f q₀ (q₀ ≫ f.base) rfl i a ha j b hb r₀ r₁ hr₀ hr₁).hom := by
    have hh := congrArg (fun e => (t.comparisonOnTest q₀ j b hb r₀ hr₀).hom ≫
      (stackPullFiberIso f q₀ (q₀ ≫ f.base) rfl).hom ≫ e.inv) hβ
    simpa only [comparisonAlongCrossAt, structuralAlongIso, Iso.trans_inv,
      Iso.symm_inv, Iso.trans_hom, Category.assoc] using hh
  have hlh := congrArg Iso.hom hl
  have hleft := congrArg (stackPullFiber (s.comparisonAlongArrow t A f)
    q₀ (q₀ ≫ f.base) rfl ≫ ·) hlh.symm
  have hright := congrArg (fun k => (t.linearTestIsoAt A q₀ j b hb r₀ hr₀).hom ≫
    A.hom r₀ r₁ k) hc
  have hfinal := hleft.trans (h.trans hright)
  with_reducible exact hfinal

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
