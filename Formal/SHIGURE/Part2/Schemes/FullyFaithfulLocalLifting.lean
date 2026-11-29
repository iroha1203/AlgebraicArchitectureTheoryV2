import Formal.SHIGURE.Part2.Schemes.StrongTransDescent
import Mathlib.CategoryTheory.HomCongr

/-! # Local lifting through a fully faithful strong transformation

Actual local preimages descend when the source comparison is an equivalence
and the target comparison is fully faithful.
-/

noncomputable section
namespace SHIGURE.SchemeDescent.FullyFaithfulLocalLifting

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type*} [Category C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

/-- Conjugating local morphisms commutes with the native pullback comparison. -/
private theorem pullHom_conjugate {X₁ X₂ Y Y' : C}
    {M M' : G.obj (.mk (op X₁))} {N N' : G.obj (.mk (op X₂))}
    (e : M' ≅ M) (d : N' ≅ N) {p : Y ⟶ X₁} {r : Y ⟶ X₂}
    (m : (G.map p.op.toLoc).toFunctor.obj M ⟶ (G.map r.op.toLoc).toFunctor.obj N)
    (g : Y' ⟶ Y) (gp : Y' ⟶ X₁) (gr : Y' ⟶ X₂)
    (hp : g ≫ p = gp) (hr : g ≫ r = gr) :
    pullHom ((G.map p.op.toLoc).toFunctor.map e.hom ≫ m ≫
      (G.map r.op.toLoc).toFunctor.map d.inv) g gp gr hp hr =
    (G.map gp.op.toLoc).toFunctor.map e.hom ≫ pullHom m g gp gr hp hr ≫
      (G.map gr.op.toLoc).toFunctor.map d.inv := by
  let cp := G.mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc (by grind)
  let cr := G.mapComp' r.op.toLoc g.op.toLoc gr.op.toLoc (by grind)
  have np := cp.hom.toNatTrans.naturality e.hom
  have nr := cr.inv.toNatTrans.naturality d.inv
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at np nr
  dsimp only [pullHom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% np, nr]

/-- Transport genuine descent data along the given local isomorphisms. -/
private def transportDescentData {T : C} {I : Type*} {U : I → C}
    {f : ∀ i, U i ⟶ T} (D : G.DescentData f)
    (M : ∀ i, G.obj (.mk (op (U i)))) (e : ∀ i, M i ≅ D.obj i) : G.DescentData f where
  obj := M
  hom _ q _ _ p r hp hr :=
    (G.map p.op.toLoc).toFunctor.map (e _).hom ≫ D.hom q p r hp hr ≫
      (G.map r.op.toLoc).toFunctor.map (e _).inv
  pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
    rw [pullHom_conjugate, D.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr]
  hom_self _ q _ p hp := by
    rw [D.hom_self q p hp]
    simp
  hom_comp _ q _ _ _ p r t hp hr ht := by
    simp only [Category.assoc]
    rw [Iso.map_inv_hom_id_assoc, ← Category.assoc (D.hom q p r hp hr), D.hom_comp]

/-- The local transport isomorphisms define an isomorphism of descent data. -/
private def transportDescentDataIso {T : C} {I : Type*} {U : I → C}
    {f : ∀ i, U i ⟶ T} (D : G.DescentData f)
    (M : ∀ i, G.obj (.mk (op (U i)))) (e : ∀ i, M i ≅ D.obj i) :
    transportDescentData D M e ≅ D :=
  DescentData.isoMk e (by
    intro Y q i j p r hp hr
    dsimp only [transportDescentData]
    simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id])

variable (η : StrongTrans F G)
  (hη : ∀ Y : C, (η.app (.mk (op Y))).toFunctor.FullyFaithful)

include hη

/-- Compare morphisms into locally isomorphic target pullbacks. -/
private def pullbackHomEquiv {X₁ X₂ Y : C}
    (M : F.obj (.mk (op X₁))) (N : F.obj (.mk (op X₂)))
    (p : Y ⟶ X₁) (r : Y ⟶ X₂) :
    ((F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map r.op.toLoc).toFunctor.obj N) ≃
      ((G.map p.op.toLoc).toFunctor.obj ((η.app (.mk (op X₁))).toFunctor.obj M) ⟶
        (G.map r.op.toLoc).toFunctor.obj ((η.app (.mk (op X₂))).toFunctor.obj N)) :=
  (hη Y).homEquiv.trans
    (Iso.homCongr ((Cat.Hom.toNatIso (η.naturality p.op.toLoc)).app M)
      ((Cat.Hom.toNatIso (η.naturality r.op.toLoc)).app N))

/-- The morphism comparison is composition with the specified local isomorphism. -/
private theorem pullbackHomEquiv_apply {X₁ X₂ Y : C}
    (M : F.obj (.mk (op X₁))) (N : F.obj (.mk (op X₂)))
    (p : Y ⟶ X₁) (r : Y ⟶ X₂)
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map r.op.toLoc).toFunctor.obj N) :
    pullbackHomEquiv η hη M N p r m = strongTransHomOnPullbacks η m := rfl

/-- Lift a compatible local morphism using fully faithful descent. -/
private def liftPullbackHom {X₁ X₂ Y : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {r : Y ⟶ X₂}
    (m : (G.map p.op.toLoc).toFunctor.obj ((η.app (.mk (op X₁))).toFunctor.obj M) ⟶
      (G.map r.op.toLoc).toFunctor.obj ((η.app (.mk (op X₂))).toFunctor.obj N)) :
    (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map r.op.toLoc).toFunctor.obj N :=
  (pullbackHomEquiv η hη M N p r).symm m

/-- The lifted morphism has the prescribed local pullback. -/
private theorem liftPullbackHom_eq {X₁ X₂ Y : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {r : Y ⟶ X₂}
    (m : (G.map p.op.toLoc).toFunctor.obj ((η.app (.mk (op X₁))).toFunctor.obj M) ⟶
      (G.map r.op.toLoc).toFunctor.obj ((η.app (.mk (op X₂))).toFunctor.obj N)) :
    strongTransHomOnPullbacks η (liftPullbackHom η hη m) = m :=
  (pullbackHomEquiv η hη M N p r).apply_symm_apply m

/-- Faithful comparison reflects equality of strong-transformation morphisms on pullbacks. -/
private theorem strongTransHomOnPullbacks_injective {X₁ X₂ Y : C}
    {M : F.obj (.mk (op X₁))} {N : F.obj (.mk (op X₂))}
    {p : Y ⟶ X₁} {r : Y ⟶ X₂} :
    Function.Injective (strongTransHomOnPullbacks η (M := M) (N := N) (p := p) (q := r)) :=
  (pullbackHomEquiv η hη M N p r).injective

/-- Lift the genuine local descent arrows through the fully faithful comparison. -/
private def liftDescentData {T : C} {I : Type*} {U : I → C}
    {f : ∀ i, U i ⟶ T} (D : G.DescentData f)
    (M : ∀ i, F.obj (.mk (op (U i))))
    (e : ∀ i, (η.app (.mk (op (U i)))).toFunctor.obj (M i) ≅ D.obj i) : F.DescentData f := by
  let D' := transportDescentData D (fun i => (η.app (.mk (op (U i)))).toFunctor.obj (M i)) e
  exact
    { obj := M
      hom _ q _ _ p r hp hr := liftPullbackHom η hη (D'.hom q p r hp hr)
      pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr := by
        apply strongTransHomOnPullbacks_injective η hη
        rw [strongTransHomOnPullbacks_pull, liftPullbackHom_eq, liftPullbackHom_eq]
        exact D'.pullHom_hom g q q' hq p r hp hr gp gr hgp hgr
      hom_self _ q _ p hp := by
        apply strongTransHomOnPullbacks_injective η hη
        rw [liftPullbackHom_eq, D'.hom_self q p hp, strongTransHomOnPullbacks_eq]
        simp [D', transportDescentData]
      hom_comp _ q _ _ _ p r t hp hr ht := by
        apply strongTransHomOnPullbacks_injective η hη
        have comp : strongTransHomOnPullbacks η
            (liftPullbackHom η hη (D'.hom q p r hp hr) ≫
              liftPullbackHom η hη (D'.hom q r t hr ht)) =
            strongTransHomOnPullbacks η (liftPullbackHom η hη (D'.hom q p r hp hr)) ≫
              strongTransHomOnPullbacks η (liftPullbackHom η hη (D'.hom q r t hr ht)) := by
          simp only [strongTransHomOnPullbacks_eq, Functor.map_comp, Category.assoc]
          rw [← Category.assoc ((η.naturality r.op.toLoc).hom.toNatTrans.app _),
            Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
        rw [comp, liftPullbackHom_eq, liftPullbackHom_eq, liftPullbackHom_eq, D'.hom_comp] }

/-- The lifted arrows retain the original isomorphism of descent data. -/
private def liftDescentDataIso {T : C} {I : Type*} {U : I → C}
    {f : ∀ i, U i ⟶ T} (D : G.DescentData f)
    (M : ∀ i, F.obj (.mk (op (U i))))
    (e : ∀ i, (η.app (.mk (op (U i)))).toFunctor.obj (M i) ≅ D.obj i) :
    (strongTransDescentFunctor η f).obj (liftDescentData η hη D M e) ≅ D := by
  let D' := transportDescentData D (fun i => (η.app (.mk (op (U i)))).toFunctor.obj (M i)) e
  refine (DescentData.isoMk (D₂ := D') (fun i => Iso.refl _) ?_) ≪≫ transportDescentDataIso D _ e
  intro Y q i j p r hp hr
  change (G.map p.op.toLoc).toFunctor.map (𝟙 _) ≫ D'.hom q p r hp hr =
    strongTransHomOnPullbacks η (liftPullbackHom η hη (D'.hom q p r hp hr)) ≫
      (G.map r.op.toLoc).toFunctor.map (𝟙 _)
  rw [liftPullbackHom_eq]
  simp

/-- Fully faithful fiber functors lift objects globally from actual local preimages,
using effective source descent and fully faithful target descent. -/
theorem exists_lift {T : C} {I : Type*} {U : I → C}
    (f : ∀ i, U i ⟶ T) [(F.toDescentData f).IsEquivalence]
    (hG : (G.toDescentData f).FullyFaithful)
    (Q : G.obj (.mk (op T))) (M : ∀ i, F.obj (.mk (op (U i))))
    (e : ∀ i, (η.app (.mk (op (U i)))).toFunctor.obj (M i) ≅
      (G.map (f i).op.toLoc).toFunctor.obj Q) :
    ∃ E : F.obj (.mk (op T)), Nonempty ((η.app (.mk (op T))).toFunctor.obj E ≅ Q) := by
  let D := liftDescentData η hη ((G.toDescentData f).obj Q) M e
  let E := (F.toDescentData f).asEquivalence.inverse.obj D
  refine ⟨E, ⟨hG.preimageIso ?_⟩⟩
  exact ((strongTransToDescentDataIso η f).app E).symm ≪≫
    (strongTransDescentFunctor η f).mapIso ((F.toDescentData f).asEquivalence.counitIso.app D) ≪≫
      liftDescentDataIso η hη ((G.toDescentData f).obj Q) M e

end SHIGURE.SchemeDescent.FullyFaithfulLocalLifting
