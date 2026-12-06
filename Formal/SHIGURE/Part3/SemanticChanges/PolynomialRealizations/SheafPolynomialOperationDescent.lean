import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCarrierDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelPullback
import Formal.SHIGURE.Part2.Schemes.FppfAlgebraDescent

/-! # Effective descent of independent bounded polynomial operations

The overlap hypothesis is equality of the original natural operations after
their native carrier identifications. Coefficient compatibility is derived
from the established coefficient classification, rather than supplied as
additional data. The existing descent of unit-module maps then glues the
coefficients and recovers the independent operation on every original test.

## Implementation notes

The unit-Hom form of the coefficient classification makes its arbitrary
pullback and linear transport directly composable with module descent.
Finite typed inputs are specialized using their actual coproduct comparison.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent MinimalScheme
open RealizationFamilies

variable {X Y Z : Scheme.{u}}

/-- Actual unit-module maps classify the independent bounded polynomial operations. -/
def polynomialOperationCoefficientEquiv (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (unitModule X ⟶ symmetricCoefficientSheaf E F d) ≃
      {η : SheafNaturalMap E F // HasSheafDegreeLE E F d η} :=
  ((symmetricCoefficientSheaf E F d).unitHomEquiv.trans
    (moduleSectionsTopEquiv (symmetricCoefficientSheaf E F d))).trans
      (symmetricCoefficientSheafNaturalEquiv E F hE hF d)

/-- The coefficient-point construction retains the original entire unit-module map. -/
private theorem operationCoefficientPoint (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (a : unitModule X ⟶ symmetricCoefficientSheaf E F d) :
    symmetricCoefficientPointPullback E F hE hF d
        (moduleSectionsTopEquiv _ ((symmetricCoefficientSheaf E F d).unitHomEquiv a)) f =
      (unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map a ≫
        (symmetricCoefficientPullbackIso f E F hE hF d).hom := by
  change (unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map
      (((symmetricCoefficientSheaf E F d).unitHomEquiv.trans
        (moduleSectionsTopEquiv (symmetricCoefficientSheaf E F d))).symm
          (((symmetricCoefficientSheaf E F d).unitHomEquiv.trans
            (moduleSectionsTopEquiv (symmetricCoefficientSheaf E F d))) a)) ≫ _ = _
  rw [Equiv.symm_apply_apply]

/-- Pulling an actual coefficient map gives the independent semantic pullback. -/
theorem polynomialOperationCoefficientEquiv_pullback (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (a : unitModule X ⟶ symmetricCoefficientSheaf E F d) :
    (polynomialOperationCoefficientEquiv ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d
        ((unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map a ≫
          (symmetricCoefficientPullbackIso f E F hE hF d).hom)).val =
      ((polynomialOperationCoefficientEquiv E F hE hF d) a).val.pullback f := by
  have h := symmetricCoefficientSectionPullback_naturalMap f E F hE hF d
    (moduleSectionsTopEquiv _ ((symmetricCoefficientSheaf E F d).unitHomEquiv a))
  rw [symmetricCoefficientSectionPullback, operationCoefficientPoint] at h
  exact h

/-- Linear input and output transport retains the actual coefficient unit-module map. -/
theorem polynomialOperationCoefficientEquiv_linearTransport {E E' F F' : X.Modules}
    (p : E' ⟶ E) (w : F ⟶ F')
    (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ)
    (a : unitModule X ⟶ symmetricCoefficientSheaf E F d) :
    (polynomialOperationCoefficientEquiv E' F' hE' hF' d
      (a ≫ tensorModuleMap w (boundedDualSheafMap p d))).val =
      ((SheafNaturalMap.ofModuleHom p).comp
        ((polynomialOperationCoefficientEquiv E F hE hF d) a).val).comp
          (SheafNaturalMap.ofModuleHom w) := by
  exact symmetricCoefficientSectionNaturalMap_linearTransport p w hE hE' hF hF' d
    (moduleSectionsTopEquiv _ ((symmetricCoefficientSheaf E F d).unitHomEquiv a))

/-- Actual carrier isomorphisms induce the corresponding contravariant-input coefficient isomorphism. -/
private def operationCoefficientLinearIso {E E' F F' : X.Modules}
    (e : E ≅ E') (w : F ≅ F') (d : ℕ) :
    symmetricCoefficientSheaf E F d ≅ symmetricCoefficientSheaf E' F' d where
  hom := tensorModuleMap w.hom (boundedDualSheafMap e.inv d)
  inv := tensorModuleMap w.inv (boundedDualSheafMap e.hom d)
  hom_inv_id := by
    rw [← tensorModuleMap_comp, ← boundedDualSheafMap_comp,
      e.hom_inv_id, w.hom_inv_id, boundedDualSheafMap_id, tensorModuleMap_id]
    rfl
  inv_hom_id := by
    rw [← tensorModuleMap_comp, ← boundedDualSheafMap_comp,
      e.inv_hom_id, w.inv_hom_id, boundedDualSheafMap_id, tensorModuleMap_id]
    rfl

/-- The coefficient comparison transports a local coefficient through a native composite. -/
private theorem operationCoefficientComposition (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (hq : g ≫ f = q) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (Scheme.Modules.pullback g).map (symmetricCoefficientPullbackIso f E F hE hF d).inv ≫
        (moduleCompositionIso f g q hq (symmetricCoefficientSheaf E F d)).hom ≫
        (symmetricCoefficientPullbackIso q E F hE hF d).hom =
      (symmetricCoefficientPullbackIso g ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d).hom ≫
      (operationCoefficientLinearIso (moduleCompositionIso f g q hq E)
        (moduleCompositionIso f g q hq F) d).hom := by
  subst q
  let a := symmetricCoefficientPullbackIso f E F hE hF d
  let b := symmetricCoefficientPullbackIso g ((Scheme.Modules.pullback f).obj E)
    ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d
  let c := (Scheme.Modules.pullbackComp g f).app (symmetricCoefficientSheaf E F d)
  let k := operationCoefficientLinearIso ((Scheme.Modules.pullbackComp g f).app E)
    ((Scheme.Modules.pullbackComp g f).app F) d
  have h := symmetricCoefficientPullbackIso_comp f g E F hE hF d
  change c.inv ≫ (Scheme.Modules.pullback g).map a.hom ≫ b.hom =
    (symmetricCoefficientPullbackIso (g ≫ f) E F hE hF d).hom ≫ k.inv at h
  have hb : b.hom = (Scheme.Modules.pullback g).map a.inv ≫ c.hom ≫
      (symmetricCoefficientPullbackIso (g ≫ f) E F hE hF d).hom ≫ k.inv := by
    have hh := congrArg (fun z => (Scheme.Modules.pullback g).map a.inv ≫ c.hom ≫ z) h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc,
      Iso.map_inv_hom_id_assoc] using hh
  have result := congrArg (fun z => z ≫ k.hom) hb
  simpa only [moduleCompositionIso, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.trans_hom, Iso.refl_hom, Category.comp_id, Category.assoc,
    Iso.inv_hom_id, Category.id_comp] using result.symm

/-- Read a local operation on the global composite test through its actual carrier comparisons. -/
def polynomialOperationAtComposite (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (hq : g ≫ f = q) (E F : X.Modules)
    (η : SheafNaturalMap ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F)) :
    SheafNaturalMap ((Scheme.Modules.pullback q).obj E) ((Scheme.Modules.pullback q).obj F) :=
  ((SheafNaturalMap.ofModuleHom (moduleCompositionIso f g q hq E).inv).comp
    (η.pullback g)).comp (SheafNaturalMap.ofModuleHom (moduleCompositionIso f g q hq F).hom)

/-- Coefficient normalization at a composite recovers the original local operation on every test. -/
private theorem operationCoefficientAtComposite (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (hq : g ≫ f = q) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (a : unitModule Y ⟶ symmetricCoefficientSheaf ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) d) :
    (polynomialOperationCoefficientEquiv ((Scheme.Modules.pullback q).obj E)
      ((Scheme.Modules.pullback q).obj F) hE.pullback hF.pullback d
        ((unitModulePullbackIso g).inv ≫ (Scheme.Modules.pullback g).map
          (a ≫ (symmetricCoefficientPullbackIso f E F hE hF d).inv) ≫
          (moduleCompositionIso f g q hq (symmetricCoefficientSheaf E F d)).hom ≫
          (symmetricCoefficientPullbackIso q E F hE hF d).hom)).val =
      polynomialOperationAtComposite f g q hq E F
        ((polynomialOperationCoefficientEquiv ((Scheme.Modules.pullback f).obj E)
          ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d) a).val := by
  rw [Functor.map_comp, Category.assoc,
    operationCoefficientComposition f g q hq E F hE hF d]
  have h := polynomialOperationCoefficientEquiv_linearTransport
    (moduleCompositionIso f g q hq E).inv (moduleCompositionIso f g q hq F).hom
    hE.pullback.pullback hE.pullback hF.pullback.pullback hF.pullback d
    ((unitModulePullbackIso g).inv ≫ (Scheme.Modules.pullback g).map a ≫
      (symmetricCoefficientPullbackIso g ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d).hom)
  rw [polynomialOperationCoefficientEquiv_pullback] at h
  simpa only [operationCoefficientLinearIso, polynomialOperationAtComposite, Category.assoc] using h

/-- The existing unit-operation descent glues maps into an arbitrary quasi-coherent module. -/
private theorem operationUnitMapGlue (cover : FppfCover.{u,v} X)
    (C : X.Modules) (qc : IsQuasiCoherentModule C)
    (a : ∀ i, unitModule (cover.X i) ⟶ (Scheme.Modules.pullback (cover.f i)).obj C)
    (preserves : ∀ {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
      (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (unitModulePullbackIso p).inv ≫ (Scheme.Modules.pullback p).map (a i) ≫
          canonicalModuleTransition cover C qc q p r hp hr =
        (unitModulePullbackIso r).inv ≫ (Scheme.Modules.pullback r).map (a j)) :
    ∃ global : unitModule X ⟶ C, ∀ i,
      (unitModulePullbackIso (cover.f i)).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map global = a i := by
  obtain ⟨global, recovers⟩ := exists_unitOperation_of_fppf cover (M := C) qc
    (fun i => (Scheme.Modules.pullback (cover.f i)).obj C)
    (fun _ => Iso.refl _) a
    (fun {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
      (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) =>
        canonicalModuleTransition cover C qc q p r hp hr)
    (by
      intro T q i j p r hp hr
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
    (by
      intro T q i j p r hp hr
      exact preserves q (i := i) (j := j) p r hp hr)
  exact ⟨global, fun i => by simpa only [Iso.refl_hom, Category.comp_id] using recovers i⟩

/-- Ordinary overlap equality of local operations generates coefficient compatibility and effective descent. -/
theorem exists_polynomialOperation_of_fppf (cover : FppfCover.{u,v} X)
    (E F : X.Modules) (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ)
    (η : ∀ i, SheafNaturalMap ((Scheme.Modules.pullback (cover.f i)).obj E)
      ((Scheme.Modules.pullback (cover.f i)).obj F))
    (bounded : ∀ i, HasSheafDegreeLE _ _ d (η i))
    (compatible : ∀ {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
      (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      polynomialOperationAtComposite (cover.f i) p q hp E F (η i) =
        polynomialOperationAtComposite (cover.f j) r q hr E F (η j)) :
    ∃ global : SheafNaturalMap E F, HasSheafDegreeLE E F d global ∧
      ∀ i, global.pullback (cover.f i) = η i := by
  let C := symmetricCoefficientSheaf E F d
  have qc : IsQuasiCoherentModule C := symmetricCoefficientSheaf_quasiCoherent E F hE hF d
  let beta (i : cover.I₀) := symmetricCoefficientPullbackIso (cover.f i) E F hE hF d
  let c (i : cover.I₀) :=
    (polynomialOperationCoefficientEquiv ((Scheme.Modules.pullback (cover.f i)).obj E)
      ((Scheme.Modules.pullback (cover.f i)).obj F) hE.pullback hF.pullback d).symm
        ⟨η i, bounded i⟩
  have recovers (i : cover.I₀) :
      (polynomialOperationCoefficientEquiv ((Scheme.Modules.pullback (cover.f i)).obj E)
        ((Scheme.Modules.pullback (cover.f i)).obj F) hE.pullback hF.pullback d (c i)).val = η i :=
    congrArg Subtype.val
      ((polynomialOperationCoefficientEquiv ((Scheme.Modules.pullback (cover.f i)).obj E)
        ((Scheme.Modules.pullback (cover.f i)).obj F) hE.pullback hF.pullback d).apply_symm_apply
          ⟨η i, bounded i⟩)
  let a (i : cover.I₀) : unitModule (cover.X i) ⟶ (Scheme.Modules.pullback (cover.f i)).obj C :=
    c i ≫ (beta i).inv
  have preserves {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
      (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
      (unitModulePullbackIso p).inv ≫ (Scheme.Modules.pullback p).map (a i) ≫
          canonicalModuleTransition cover C qc q p r hp hr =
        (unitModulePullbackIso r).inv ≫ (Scheme.Modules.pullback r).map (a j) := by
    have normalized :
        (unitModulePullbackIso p).inv ≫ (Scheme.Modules.pullback p).map (a i) ≫
            (moduleCompositionIso (cover.f i) p q hp C).hom ≫
            (symmetricCoefficientPullbackIso q E F hE hF d).hom =
          (unitModulePullbackIso r).inv ≫ (Scheme.Modules.pullback r).map (a j) ≫
            (moduleCompositionIso (cover.f j) r q hr C).hom ≫
            (symmetricCoefficientPullbackIso q E F hE hF d).hom := by
      apply (polynomialOperationCoefficientEquiv ((Scheme.Modules.pullback q).obj E)
        ((Scheme.Modules.pullback q).obj F) hE.pullback hF.pullback d).injective
      apply Subtype.ext
      rw [operationCoefficientAtComposite, operationCoefficientAtComposite, recovers i, recovers j]
      exact compatible q p r hp hr
    apply (cancel_mono ((moduleCompositionIso (cover.f j) r q hr C).hom ≫
      (symmetricCoefficientPullbackIso q E F hE hF d).hom)).mp
    rw [canonicalModuleTransition_eq_composition]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using normalized
  have glued : ∃ global : unitModule X ⟶ C, ∀ i,
      (unitModulePullbackIso (cover.f i)).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map global = a i :=
    operationUnitMapGlue cover C qc a preserves
  obtain ⟨global, global_recovers⟩ := glued
  refine ⟨(polynomialOperationCoefficientEquiv E F hE hF d global).val,
    (polynomialOperationCoefficientEquiv E F hE hF d global).property, fun i => ?_⟩
  have recoveredCoefficient :
      (unitModulePullbackIso (cover.f i)).inv ≫
          (Scheme.Modules.pullback (cover.f i)).map global ≫ (beta i).hom = c i := by
    have h := congrArg (fun z => z ≫ (beta i).hom) (global_recovers i)
    simpa only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  rw [← polynomialOperationCoefficientEquiv_pullback (cover.f i) E F hE hF d global,
    recoveredCoefficient]
  exact recovers i

section TypedPrimitive

variable {S : Type u} (cover : FppfCover.{u,v} X) (rank : S → ℕ)
  (D : S → FppfModuleDescentData cover)
  (localRanks : ∀ s i, IsFiniteLocallyFreeOfRank ((D s).obj i).obj (rank s))

/-- The actual finite input counit retains every original variable position. -/
def descendedPolynomialInputIso (Γ : List S) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).obj
      (polynomialInputModule (descendedPolynomialCarrier cover rank D localRanks) Γ) ≅
        polynomialInputModule (fun s => ((D s).obj i).obj) Γ :=
  PreservesCoproduct.iso (Scheme.Modules.pullback (cover.f i))
      (fun p : (Σ s, Var Γ s) => descendedPolynomialCarrier cover rank D localRanks p.1) ≪≫
    Limits.Sigma.mapIso (fun p : (Σ s, Var Γ s) =>
      descendedPolynomialCarrierIso cover rank D localRanks i p.1)

/-- Transport an original local primitive through the actual input and output carrier counits. -/
def polynomialOperationOnDescendedCarriers (Γ : List S) (t : S)
    (η : ∀ i, SheafNaturalMap
      (polynomialInputModule (fun s => ((D s).obj i).obj) Γ) (((D t).obj i).obj))
    (i : cover.I₀) :
    SheafNaturalMap ((Scheme.Modules.pullback (cover.f i)).obj
      (polynomialInputModule (descendedPolynomialCarrier cover rank D localRanks) Γ))
      ((Scheme.Modules.pullback (cover.f i)).obj
        (descendedPolynomialCarrier cover rank D localRanks t)) :=
  ((SheafNaturalMap.ofModuleHom (descendedPolynomialInputIso cover rank D localRanks Γ i).hom).comp
    (η i)).comp (SheafNaturalMap.ofModuleHom
      (descendedPolynomialCarrierIso cover rank D localRanks i t).inv)

/-- The original degree bound survives the native finite-input and output counit identifications. -/
private theorem polynomialOperationOnDescendedCarriers_degree (Γ : List S) (t : S) (d : ℕ)
    (η : ∀ i, SheafNaturalMap
      (polynomialInputModule (fun s => ((D s).obj i).obj) Γ) (((D t).obj i).obj))
    (bounded : ∀ i, HasSheafDegreeLE _ _ d (η i)) (i : cover.I₀) :
    HasSheafDegreeLE _ _ d
      (polynomialOperationOnDescendedCarriers cover rank D localRanks Γ t η i) :=
  (bounded i).linearTransport
    (descendedPolynomialInputIso cover rank D localRanks Γ i).hom
    (descendedPolynomialCarrierIso cover rank D localRanks i t).inv
    (polynomialInputModule_finiteLocallyFree _ Γ (fun s => (localRanks s i).1))
    (polynomialInputModule_finiteLocallyFree _ Γ
      (fun s => (descendedPolynomialCarrier_rank cover rank D localRanks s).1)).pullback
    (localRanks t i).1 (descendedPolynomialCarrier_rank cover rank D localRanks t).1.pullback d

/-- Original bounded typed primitives descend and are recovered as entire local natural operations. -/
theorem exists_descendedPolynomialPrimitive (Γ : List S) (t : S) (d : ℕ)
    (η : ∀ i, SheafNaturalMap
      (polynomialInputModule (fun s => ((D s).obj i).obj) Γ) (((D t).obj i).obj))
    (bounded : ∀ i, HasSheafDegreeLE _ _ d (η i))
    (compatible : ∀ {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
      (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      polynomialOperationAtComposite (cover.f i) p q hp
          (polynomialInputModule (descendedPolynomialCarrier cover rank D localRanks) Γ)
          (descendedPolynomialCarrier cover rank D localRanks t)
          (polynomialOperationOnDescendedCarriers cover rank D localRanks Γ t η i) =
        polynomialOperationAtComposite (cover.f j) r q hr
          (polynomialInputModule (descendedPolynomialCarrier cover rank D localRanks) Γ)
          (descendedPolynomialCarrier cover rank D localRanks t)
          (polynomialOperationOnDescendedCarriers cover rank D localRanks Γ t η j)) :
    ∃ global : SheafNaturalMap
        (polynomialInputModule (descendedPolynomialCarrier cover rank D localRanks) Γ)
        (descendedPolynomialCarrier cover rank D localRanks t),
      HasSheafDegreeLE _ _ d global ∧ ∀ i,
        ((SheafNaturalMap.ofModuleHom
          (descendedPolynomialInputIso cover rank D localRanks Γ i).inv).comp
            (global.pullback (cover.f i))).comp (SheafNaturalMap.ofModuleHom
              (descendedPolynomialCarrierIso cover rank D localRanks i t).hom) = η i := by
  obtain ⟨global, degree, recovers⟩ := exists_polynomialOperation_of_fppf cover
    (polynomialInputModule (descendedPolynomialCarrier cover rank D localRanks) Γ)
    (descendedPolynomialCarrier cover rank D localRanks t)
    (polynomialInputModule_finiteLocallyFree _ Γ
      (fun s => (descendedPolynomialCarrier_rank cover rank D localRanks s).1))
    (descendedPolynomialCarrier_rank cover rank D localRanks t).1 d
    (polynomialOperationOnDescendedCarriers cover rank D localRanks Γ t η)
    (polynomialOperationOnDescendedCarriers_degree cover rank D localRanks Γ t d η bounded)
    compatible
  refine ⟨global, degree, fun i => ?_⟩
  rw [recovers i]
  apply SheafNaturalMap.ext
  intro T g x
  change ((η i).app T g
      ((x ≫ (Scheme.Modules.pullback g).map
        (descendedPolynomialInputIso cover rank D localRanks Γ i).inv) ≫
        (Scheme.Modules.pullback g).map
          (descendedPolynomialInputIso cover rank D localRanks Γ i).hom) ≫
      (Scheme.Modules.pullback g).map
        (descendedPolynomialCarrierIso cover rank D localRanks i t).inv) ≫
      (Scheme.Modules.pullback g).map
        (descendedPolynomialCarrierIso cover rank D localRanks i t).hom = (η i).app T g x
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end TypedPrimitive

end SHIGURE.PolynomialRealizations
