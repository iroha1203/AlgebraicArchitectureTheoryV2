import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumFrame
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison

/-! # Descend the original parameter using the existing module-map API -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies PolynomialRealizations

/-- Use two compatible target isomorphisms to transfer the Proposition 7.9 parameter square to
pulled carriers. -/
private theorem transportTargetSquare {C : Type*} [Category* C]
    {A A' B B' N N' : C}
    (a : A ⟶ B) (b : A' ⟶ B') (e : N ≅ B) (f : N' ≅ B')
    (source : A ⟶ A') (transition : B ⟶ B') (target : N ⟶ N')
    (h : a ≫ transition = source ≫ b) (comm : e.hom ≫ transition = target ≫ f.hom) :
    (a ≫ e.inv) ≫ target = source ≫ (b ≫ f.inv) := by
  apply (cancel_mono f.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← comm, Iso.inv_hom_id_assoc]
  exact h

variable {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {N : X.Modules} (hN : IsQuasiCoherentModule N)
    {B : FppfModuleDescentData cover}
    (ε : (fppfModuleComparison cover).obj ⟨N, hN⟩ ≅ B)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (B.obj r).obj)

/-- Evaluate the given fppf descent isomorphism at a cover member to identify the Proposition 7.9
target module. -/
private noncomputable abbrev parameterCounitAt (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).obj N ≅ (B.obj i).obj :=
  (ObjectProperty.ι _).mapIso ((fppfModuleDescentEvaluation cover i).mapIso ε)

/-- Use the inverse local counit to express a Theorem 8.6 parameter between pullbacks of global
modules. -/
private noncomputable abbrev normalizedComponent (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).obj (Marked.freeModuleSheaf X 1) ⟶
      (Scheme.Modules.pullback (cover.f i)).obj N :=
  normalizedFreeParameterComponent cover B p i ≫ (parameterCounitAt cover hN ε i).inv

/-- Combine datum compatibility and counit naturality to apply Proposition 7.9 map descent to the
parameter. -/
private theorem normalizedComponent_comm
    (compatible : ParameterDatumCompatible cover B p)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (a : Y ⟶ cover.X i) (b : Y ⟶ cover.X j) (ha : a ≫ cover.f i = q) (hb : b ≫ cover.f j = q) :
    (Scheme.Modules.pullback a).map (normalizedComponent cover hN ε p i) ≫
        canonicalModuleTransition cover N hN q a b ha hb =
      canonicalModuleTransition cover (Marked.freeModuleSheaf X 1)
          (freeModuleSheaf_quasiCoherent X 1) q a b ha hb ≫
        (Scheme.Modules.pullback b).map (normalizedComponent cover hN ε p j) := by
  let F := Scheme.Modules.pullback a
  let G := Scheme.Modules.pullback b
  let e := parameterCounitAt cover hN ε i
  let f := parameterCounitAt cover hN ε j
  let source := canonicalModuleTransition cover (Marked.freeModuleSheaf X 1)
    (freeModuleSheaf_quasiCoherent X 1) q a b ha hb
  let localTransition := (B.hom q a b ha hb).hom
  let target := canonicalModuleTransition cover N hN q a b ha hb
  have native : F.map (normalizedFreeParameterComponent cover B p i) ≫ localTransition =
      source ≫ G.map (normalizedFreeParameterComponent cover B p j) :=
    normalizedFreeParameterComponent_comm cover B p compatible q a b ha hb
  have counit : (F.mapIso e).hom ≫ localTransition = target ≫ (G.mapIso f).hom :=
    moduleDatumMap_comm cover ε.hom q a b ha hb
  have h := transportTargetSquare (F.map (normalizedFreeParameterComponent cover B p i))
    (G.map (normalizedFreeParameterComponent cover B p j)) (F.mapIso e) (G.mapIso f)
    source localTransition target native counit
  simpa only [normalizedComponent, Functor.map_comp, Functor.mapIso_inv, F, G, e, f, source, target]
    using h

/-- Descend the compatible original maps between the given free line and
the specified quasi-coherent carrier, and recover them through its counit. -/
theorem exists_freeParameter_of_fppf
    (compatible : ParameterDatumCompatible cover B p) :
    ∃ H : Marked.freeModuleSheaf X 1 ⟶ N, ∀ i,
      (Scheme.Modules.pullback (cover.f i)).map H ≫ (ε.hom.hom i).hom =
        normalizedFreeParameterComponent cover B p i := by
  obtain ⟨H, recovery⟩ := exists_moduleMap_of_fppf_compatible cover
    (freeModuleSheaf_quasiCoherent X 1) hN (normalizedComponent cover hN ε p)
    (fun {_} q {_ _} a b ha hb => normalizedComponent_comm cover hN ε p compatible q a b ha hb)
  refine ⟨H, fun i => ?_⟩
  let e := parameterCounitAt cover hN ε i
  change (Scheme.Modules.pullback (cover.f i)).map H ≫ e.hom = _
  rw [recovery i]
  change (normalizedFreeParameterComponent cover B p i ≫ e.inv) ≫ e.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
