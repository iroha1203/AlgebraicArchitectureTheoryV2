import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleLinearReadout

/-! # Componentwise further-test readings of pullback descent comparisons -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u
/-- The scheme-indexed pseudofunctor of quasi-coherent module sheaves supplies the descent and
pullback comparisons below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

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
    (hc : ∀ i, e'.hom.hom i =
      (P.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
        (P.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) ≫ k.hom.hom i)
    {Y : C} (q : Y ⟶ S') (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q) :
    (atlasDescentTestIso P e' q i a ha).hom =
      (P.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc).inv.toNatTrans.app M ≫
        (atlasDescentTestIso P e (q ≫ p) i (a ≫ r i)
          (by rw [Category.assoc, w, ← Category.assoc, ha])).hom ≫
        (P.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc).hom.toNatTrans.app
          (D.obj i) ≫ (P.map a.op.toLoc).toFunctor.map (k.hom.hom i) := by
  calc
    _ = (atlasDescentTestIso P (atlasDescentPullbackComparison P w e) q i a ha).hom ≫
        (P.map a.op.toLoc).toFunctor.map (k.hom.hom i) := by
      simp only [atlasDescentTestIso_hom, hc, atlasDescentPullbackComparison_component,
        CategoryTheory.Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [atlasDescentTestIso_baseChange]
      simp only [Category.assoc]

end SHIGURE.SchemeDescent
