import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison

/-! # Full faithfulness of the actual polynomial descent comparison

The carrier comparison is imported as a checked interface. Its actual native
transition readout gives compatible all-arrow descent for the original
polynomial comparison, retaining every primitive-preserving sheaf map.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Opposite SchemeDescent

variable (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)

/-- A module comparison arrow determines every transition after the specified local carrier identifications. -/
private theorem moduleDatumTransition_of_components
    (M : X.Modules) (hM : IsQuasiCoherentModule M) (D : FppfModuleDescentData cover)
    (e : D ⟶ (fppfModuleComparison cover).obj ⟨M, hM⟩)
    (hobj : ∀ k, (D.obj k).obj = (Scheme.Modules.pullback (cover.f k)).obj M)
    (hcomponent : ∀ k, (e.hom k).hom = eqToHom (hobj k))
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (D.hom q p r hp hr).hom =
      eqToHom (congrArg (Scheme.Modules.pullback p).obj (hobj i)) ≫
        RealizationFamilies.canonicalModuleTransition cover M hM q p r hp hr ≫
          eqToHom (congrArg (Scheme.Modules.pullback r).obj (hobj j)).symm := by
  have h := moduleDatumMap_comm cover e q p r hp hr
  change (Scheme.Modules.pullback p).map (e.hom i).hom ≫
      RealizationFamilies.canonicalModuleTransition cover M hM q p r hp hr =
    (D.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (e.hom j).hom at h
  rw [hcomponent i, hcomponent j, eqToHom_map, eqToHom_map] at h
  apply (cancel_mono (eqToHom (congrArg (Scheme.Modules.pullback r).obj (hobj j)))).mp
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h.symm

/-- A canonical polynomial transition is the canonical actual module transition at every sort. -/
theorem polynomialComparison_hom_onSort (A : SheafPolynomialModel X T rank d)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (s : T.signature.SortType) :
    (((fppfPolynomialComparison T rank d cover).obj A).hom q p r hp hr).onSort s =
      RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
        (A.carrierRank s).1.quasiCoherent q p r hp hr := by
  let D₀ := polynomialCarrierDescentData T rank d cover
    ((fppfPolynomialComparison T rank d cover).obj A) s
  have hobj (k : cover.I₀) :
      (D₀.obj k).obj = (Scheme.Modules.pullback (cover.f k)).obj (A.str.carrier s) := rfl
  have component (k : cover.I₀) :
      ((polynomialComparisonCarrierIso T rank d cover A s).hom.hom k).hom =
        eqToHom (hobj k) := by
    exact polynomialComparisonCarrierIso_hom_hom T rank d cover A s k
  have h := moduleDatumTransition_of_components cover (A.str.carrier s)
    (A.carrierRank s).1.quasiCoherent D₀
    (polynomialComparisonCarrierIso T rank d cover A s).hom hobj component q p r hp hr
  have native : (D₀.hom q p r hp hr).hom =
      RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
        (A.carrierRank s).1.quasiCoherent q p r hp hr := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
  exact (polynomialCarrierDescentData_hom T rank d cover
    ((fppfPolynomialComparison T rank d cover).obj A) q p r hp hr s).symm.trans native

/-- Composition in the actual quasi-coherent fiber retains the original module-sheaf composite. -/
private theorem quasiCoherentModule_comp_hom {Z : Scheme.{u}}
    {A B D : quasiCoherentModulesPseudofunctor.obj (.mk (op Z))}
    (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Identity maps on actual scheme-module sheaves cancel around every original sheaf map. -/
private theorem module_identity_sandwich {Z : Scheme.{u}} {M N : Z.Modules} (f : M ⟶ N) :
    (𝟙 M ≫ f ≫ 𝟙 N) = f := by
  exact (CategoryTheory.Category.id_comp (f ≫ 𝟙 N)).trans (CategoryTheory.Category.comp_id f)

/-- The strong carrier functor maps each model arrow to its original whole sheaf component. -/
private theorem polynomialCarrierStrongTrans_map_hom {Z : Scheme.{u}}
    {A B : SheafPolynomialModel Z T rank d} (H : SheafPolynomialHom A B)
    (s : T.signature.SortType) :
    (((polynomialCarrierStrongTrans T rank d s).app (.mk (op Z))).toFunctor.map H).hom =
      H.onSort s := rfl

/-- An abstract arrow between canonical module data has the native canonical transition square. -/
private theorem moduleCanonicalMap_comm
    (M N : X.Modules) (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (m : (fppfModuleComparison cover).obj ⟨M, hM⟩ ⟶
      (fppfModuleComparison cover).obj ⟨N, hN⟩)
    {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map (m.hom i).hom ≫
        RealizationFamilies.canonicalModuleTransition cover N hN q p r hp hr =
      RealizationFamilies.canonicalModuleTransition cover M hM q p r hp hr ≫
        (Scheme.Modules.pullback r).map (m.hom j).hom := by
  exact moduleDatumMap_comm cover m q p r hp hr

/-- The strong transformation sends a polynomial comparison arrow to its original canonical module comparison arrow. -/
private def polynomialCanonicalCarrierMap {A B : SheafPolynomialModel X T rank d}
    (m : (fppfPolynomialComparison T rank d cover).obj A ⟶
      (fppfPolynomialComparison T rank d cover).obj B) (s : T.signature.SortType) :
    (fppfModuleComparison cover).obj ((polynomialQuasiCoherentCarrier T rank d X s).obj A) ⟶
      (fppfModuleComparison cover).obj ((polynomialQuasiCoherentCarrier T rank d X s).obj B) :=
  (polynomialComparisonCarrierIso T rank d cover A s).inv ≫
    (strongTransDescentFunctor (polynomialCarrierStrongTrans T rank d s) cover.f).map m ≫
      (polynomialComparisonCarrierIso T rank d cover B s).hom

/-- The module descent arrow retains the entire original local sheaf map at each sort and member. -/
private theorem polynomialCanonicalCarrierMap_hom {A B : SheafPolynomialModel X T rank d}
    (m : (fppfPolynomialComparison T rank d cover).obj A ⟶
      (fppfPolynomialComparison T rank d cover).obj B) (s : T.signature.SortType) (i : cover.I₀) :
    ((polynomialCanonicalCarrierMap T rank d cover m s).hom i).hom = (m.hom i).onSort s := by
  simp only [polynomialCanonicalCarrierMap, DescentData.comp_hom,
    quasiCoherentModule_comp_hom,
    polynomialComparisonCarrierIso_inv_hom, polynomialComparisonCarrierIso_hom_hom,
    strongTransDescentFunctor_map_hom, polynomialCarrierStrongTrans_map_hom]
  exact module_identity_sandwich ((m.hom i).onSort s)

/-- The original descent morphism square gives exactly the module compatibility needed for all-arrow descent. -/
private theorem polynomialComparison_map_compatible {A B : SheafPolynomialModel X T rank d}
    (m : (fppfPolynomialComparison T rank d cover).obj A ⟶
      (fppfPolynomialComparison T rank d cover).obj B)
    (s : T.signature.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map ((m.hom i).onSort s) ≫
        RealizationFamilies.canonicalModuleTransition cover (B.str.carrier s)
          (B.carrierRank s).1.quasiCoherent q p r hp hr =
      RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
          (A.carrierRank s).1.quasiCoherent q p r hp hr ≫
        (Scheme.Modules.pullback r).map ((m.hom j).onSort s) := by
  have h := moduleCanonicalMap_comm cover (A.str.carrier s) (B.str.carrier s)
    (A.carrierRank s).1.quasiCoherent (B.carrierRank s).1.quasiCoherent
    (polynomialCanonicalCarrierMap T rank d cover m s) q p r hp hr
  rw [polynomialCanonicalCarrierMap_hom T rank d cover m s i,
    polynomialCanonicalCarrierMap_hom T rank d cover m s j] at h
  exact h

/-- Reconstruct the actual global arrow from every compatible local polynomial model arrow. -/
def polynomialComparisonPreimage {A B : SheafPolynomialModel X T rank d}
    (m : (fppfPolynomialComparison T rank d cover).obj A ⟶
      (fppfPolynomialComparison T rank d cover).obj B) : SheafPolynomialHom A B :=
  Classical.choose (SheafPolynomialHom.existsUnique_of_fppf cover (fun i => m.hom i)
    (polynomialComparison_map_compatible T rank d cover m))

/-- Its restrictions retain every whole original local arrow, including all primitive equations. -/
theorem polynomialComparisonPreimage_recovers {A B : SheafPolynomialModel X T rank d}
    (m : (fppfPolynomialComparison T rank d cover).obj A ⟶
      (fppfPolynomialComparison T rank d cover).obj B) (i : cover.I₀) :
    (polynomialComparisonPreimage T rank d cover m).pullback (cover.f i) = m.hom i :=
  (Classical.choose_spec (SheafPolynomialHom.existsUnique_of_fppf cover (fun i => m.hom i)
    (polynomialComparison_map_compatible T rank d cover m))).1 i

/-- The actual comparison is fully faithful on every primitive-preserving linear arrow. -/
def fppfPolynomialComparison_fullyFaithful :
    (fppfPolynomialComparison T rank d cover).FullyFaithful where
  preimage := polynomialComparisonPreimage T rank d cover
  map_preimage m := by
    apply DescentData.hom_ext
    intro i
    exact polynomialComparisonPreimage_recovers T rank d cover m i
  preimage_map m := by
    apply SheafPolynomialHom.ext_of_fppf cover
    intro i
    exact polynomialComparisonPreimage_recovers T rank d cover
      ((fppfPolynomialComparison T rank d cover).map m) i

end SHIGURE.PolynomialRealizations
