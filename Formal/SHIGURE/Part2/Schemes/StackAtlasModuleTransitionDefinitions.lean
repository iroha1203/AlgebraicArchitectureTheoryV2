import Formal.SHIGURE.Part2.Schemes.StackAtlasModulePullbackComparison
import Formal.SHIGURE.Part2.Schemes.StackStructuralPullback

/-! # Actual test comparisons and their original structural arrows -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u

/-- Pulling an already pulled-back map to an identified composite base map gives the direct
pullback map, since the composition constraint is natural. -/
private theorem atlasPullHom_map {P : StackGeometry.SchemePF.{u}}
    {X Y Z : Scheme.{u}} {M N : P.obj (.mk (op X))} (m : M ⟶ N)
    (j : Y ⟶ X) (k : Z ⟶ Y) (q : Z ⟶ X) (eq : k ≫ j = q) :
    pullHom ((P.map j.op.toLoc).toFunctor.map m) k q q eq eq =
      (P.map q.op.toLoc).toFunctor.map m := by
  let c := P.mapComp' j.op.toLoc k.op.toLoc q.op.toLoc (congrArg (fun z => z.op.toLoc) eq)
  have h : (P.map q.op.toLoc).toFunctor.map m ≫ c.hom.toNatTrans.app N =
      c.hom.toNatTrans.app M ≫ (P.map k.op.toLoc).toFunctor.map
        ((P.map j.op.toLoc).toFunctor.map m) := c.hom.toNatTrans.naturality m
  change c.hom.toNatTrans.app M ≫ _ ≫ c.inv.toNatTrans.app N = _
  rw [← Category.assoc, ← h, Category.assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T T' : CoGrothendieck F}

/-- The structural comparison is transported by the actual vertical iso. -/
theorem transport_comparisonOnTest (s : StackAtlasLocalLifts F x T)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (s.transport e).comparisonOnTest q i a ha r hr =
      s.comparisonOnTest q i a ha r hr ≪≫ (F.map q.op.toLoc).toFunctor.mapIso e := by
  apply Iso.ext
  dsimp only [comparisonOnTest, stackAtlasPullIso, transport, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom]
  rw [stackAtlasPullHom_comp _ _ a r q q hr ha ha,
    atlasPullHom_map e.hom (s.cover.f i) a q ha]

/-- Identical actual chart maps give identical original comparisons. -/
theorem comparisonOnTest_congr (s : StackAtlasLocalLifts F x T)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a b : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hra : a ≫ s.leg i = r) (hrb : b ≫ s.leg i = r) (hab : a = b) :
    s.comparisonOnTest q i a ha r hra = s.comparisonOnTest q i b hb r hrb := by
  cases hab
  rfl

/-- The actual structural arrow between the two original atlas readings. -/
def structuralAlongIso (s : StackAtlasLocalLifts F x T) (t : StackAtlasLocalLifts F x T')
    (f : T' ⟶ T) [IsIso f.fiber] {Y : Scheme.{u}}
    (q₀ : Y ⟶ T'.base) (q₁ : Y ⟶ T.base) (hf : q₀ ≫ f.base = q₁)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q₁)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q₀)
    (r₀ r₁ : Y ⟶ X) (hr₀ : b ≫ t.leg j = r₀) (hr₁ : a ≫ s.leg i = r₁) :
    (F.map r₀.op.toLoc).toFunctor.obj x ≅ (F.map r₁.op.toLoc).toFunctor.obj x :=
  t.comparisonOnTest q₀ j b hb r₀ hr₀ ≪≫ stackPullFiberIso f q₀ q₁ hf ≪≫
    (s.comparisonOnTest q₁ i a ha r₁ hr₁).symm

/-- A test comparison from any two genuine lifting covers. -/
def comparisonAlong (s : StackAtlasLocalLifts F x T) (t : StackAtlasLocalLifts F x T')
    (A : StackAtlasModuleAction F x) (f : T' ⟶ T) [IsIso f.fiber] :
    (quasiCoherentModulesPseudofunctor.map f.base.op.toLoc).toFunctor.obj (s.descendedModule A) ≅ t.descendedModule A :=
  s.descendedPullbackIso A f.base ≪≫
    (s.pullback f.base).descendedTransportIso A (asIso f.fiber).symm ≪≫
    ((s.pullback f.base).transport (asIso f.fiber).symm).changeLifts t A

/-- The comparison of original atlas labels uses the original stack
structural arrow, in its correct contravariant direction. -/
def comparisonAlongCross (s : StackAtlasLocalLifts F x T) (t : StackAtlasLocalLifts F x T')
    (f : T' ⟶ T) [IsIso f.fiber] {Y : Scheme.{u}} (q : Y ⟶ T'.base)
    (i : s.cover.I₀) (a : Y ⟶ (s.cover.pullback₁ f.base).X i)
    (ha : a ≫ (s.cover.pullback₁ f.base).f i = q)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q) :
    (F.map ((a ≫ s.cover.pullbackHom f.base i) ≫ s.leg i).op.toLoc).toFunctor.obj x ≅
      (F.map (b ≫ t.leg j).op.toLoc).toFunctor.obj x :=
  s.comparisonOnTest (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
    (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) _ rfl ≪≫
    (stackPullFiberIso f q (q ≫ f.base) rfl).symm ≪≫
    (t.comparisonOnTest q j b hb _ rfl).symm

/-- The actual structural arrow between the generated quasi-coherent
modules is the inverse of the genuine pullback comparison. -/
def comparisonAlongArrow (s : StackAtlasLocalLifts F x T) (t : StackAtlasLocalLifts F x T')
    (A : StackAtlasModuleAction F x) (f : T' ⟶ T) [IsIso f.fiber] :
    (⟨T'.base,t.descendedModule A⟩ : CoGrothendieck quasiCoherentModulesPseudofunctor.{u}) ⟶
      ⟨T.base,s.descendedModule A⟩ :=
  ⟨f.base,(s.comparisonAlong t A f).inv⟩

end StackAtlasLocalLifts

namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} (A : StackAtlasModuleAction F x)

/-- The original chosen-cover test comparison is this same actual comparison. -/
theorem testComparisonIso_eq_comparisonAlong
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {T T' : CoGrothendieck F} (f : T' ⟶ T) :
    letI := hF T'.base
    A.testComparisonIso atlas hF f =
      (testLifts atlas T).comparisonAlong (testLifts atlas T') A f := by
  letI := hF T'.base
  rfl

end StackAtlasModuleAction
end SHIGURE.SchemeDescent
