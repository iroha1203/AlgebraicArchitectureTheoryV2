import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleLinearReadout

/-! # Componentwise further-test readings of pullback descent comparisons

The two formulas are regular definitions so the kernel can match their arguments without
expanding the pullback functors. The `reducible` attribute also exposes their equations to
`simp only` when downstream proofs use the component and test theorems as rewrite rules.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u
/-- The scheme-indexed pseudofunctor of quasi-coherent module sheaves supplies the descent and
pullback comparisons below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The chart equation for a chosen isomorphism of pulled descent data.
With a constant coefficient category, a singleton identity chart, and identity comparisons
`e` and `k`, the identity comparison `c` satisfies the formula. Taking `c` to be negation
on the additive group of integers gives the false equation `-id = id`. -/
@[reducible] def AtlasPullbackComponentFormula {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : P.obj (.mk (op S))} {D : P.DescentData f} {E : P.DescentData g}
    (e : (P.toDescentData f).obj M ≅ D)
    (k : (Pseudofunctor.DescentData.pullFunctor P (α := id) w).obj D ≅ E)
    (c : (P.toDescentData g).obj ((P.map p.op.toLoc).toFunctor.obj M) ≅ E) (i : ι) : Prop :=
  c.hom.hom i =
      (P.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
        (P.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) ≫ k.hom.hom i

/-- The component formula holds exactly when the chart map factors through the three comparisons. -/
theorem AtlasPullbackComponentFormula.iff {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : P.obj (.mk (op S))} {D : P.DescentData f} {E : P.DescentData g}
    (e : (P.toDescentData f).obj M ≅ D)
    (k : (Pseudofunctor.DescentData.pullFunctor P (α := id) w).obj D ≅ E)
    (c : (P.toDescentData g).obj ((P.map p.op.toLoc).toFunctor.obj M) ≅ E) (i : ι) :
    AtlasPullbackComponentFormula P w e k c i ↔
      c.hom.hom i =
        (P.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
          (P.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) ≫ k.hom.hom i := Iff.rfl

/-- Read a specified comparison on a chart of a base change.
On the same singleton identity chart with identity `e` and `k`, the identity test reads off
the component of `e'`. The formula holds for the identity on the integers and fails for negation. -/
@[reducible] def AtlasPullbackTestFormula {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : P.obj (.mk (op S))} {D : P.DescentData f} {E : P.DescentData g}
    (e : (P.toDescentData f).obj M ≅ D)
    (e' : (P.toDescentData g).obj ((P.map p.op.toLoc).toFunctor.obj M) ≅ E)
    (k : (Pseudofunctor.DescentData.pullFunctor P (α := id) w).obj D ≅ E)
    {Y : C} (q : Y ⟶ S') (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q) : Prop :=
  (atlasDescentTestIso P e' q i a ha).hom =
      (P.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫
        (atlasDescentTestIso P e (q ≫ p) i (a ≫ r i)
          (atlasTestLeg_comp (w i) ha)).hom ≫
        (P.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
          (D.obj i) ≫ (P.map a.op.toLoc).toFunctor.map (k.hom.hom i)

/-- A pulled chart comparison with its specified component factorization has the original
composite-test readout between the base and chart composition constraints. -/
theorem atlasDescentTestIso_componentBaseChange {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : P.obj (.mk (op S))} {D : P.DescentData f} {E : P.DescentData g}
    (e : (P.toDescentData f).obj M ≅ D)
    (e' : (P.toDescentData g).obj ((P.map p.op.toLoc).toFunctor.obj M) ≅ E)
    (k : (Pseudofunctor.DescentData.pullFunctor P (α := id) w).obj D ≅ E)
    (hc : ∀ i, AtlasPullbackComponentFormula P w e k e' i)
    {Y : C} (q : Y ⟶ S') (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q) :
    AtlasPullbackTestFormula P w e e' k q i a ha := by
  unfold AtlasPullbackComponentFormula at hc
  calc
    _ = (atlasDescentTestIso P (atlasDescentPullbackComparison P w e) q i a ha).hom ≫
        (P.map a.op.toLoc).toFunctor.map (k.hom.hom i) := by
      simp only [atlasDescentTestIso_hom, hc, atlasDescentPullbackComparison_component,
        CategoryTheory.Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [atlasDescentTestIso_baseChange]
      simp only [Category.assoc]

end SHIGURE.SchemeDescent
