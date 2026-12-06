import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialOperationDescent

/-! # The recovered actual equational polynomial models

The input is the original polynomial pseudofunctor's descent datum. Its
carrier counits and primitive-preserving transitions generate compatibility
of the independently supplied bounded operations. Actual local structure
isomorphisms then reflect the original unconditional polynomial equations.
The final comparison retains every original object and linear arrow.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open RealizationFamilies

variable {X Y Z : Scheme.{u}}

/-- The actual finite coproduct comparison for the original typed positions. -/
private abbrev inputBaseIso {S : Type u} (f : Y ⟶ X) (C : S → X.Modules) (Γ : List S) :=
  PreservesCoproduct.iso (Scheme.Modules.pullback f) (fun a : (Σ s, Var Γ s) => C a.1)

/-- The coproduct comparison sends each actual pulled inclusion to its original named inclusion. -/
private theorem inputBaseIso_inclusion {S : Type u} (f : Y ⟶ X)
    (C : S → X.Modules) (Γ : List S) (a : Σ s, Var Γ s) :
    (Scheme.Modules.pullback f).map (Sigma.ι (fun a : (Σ s, Var Γ s) => C a.1) a) ≫
        (inputBaseIso f C Γ).hom =
      Sigma.ι (fun a : (Σ s, Var Γ s) => (Scheme.Modules.pullback f).obj (C a.1)) a := by
  apply (cancel_mono (inputBaseIso f C Γ).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [inputBaseIso, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]

/-- The native counit at a composite test identifies the global carrier with the original local carrier. -/
private def compositeCarrierIso {S : Type u} (f : Y ⟶ X) (p : Z ⟶ Y)
    (q : Z ⟶ X) (hp : p ≫ f = q) (C : S → X.Modules) (L : S → Y.Modules)
    (e : ∀ s, (Scheme.Modules.pullback f).obj (C s) ≅ L s) (s : S) :
    (Scheme.Modules.pullback q).obj (C s) ≅ (Scheme.Modules.pullback p).obj (L s) :=
  (moduleCompositionIso f p q hp (C s)).symm ≪≫ (Scheme.Modules.pullback p).mapIso (e s)

/-- Finite inputs commute with native composite carrier identifications at every original position. -/
private theorem inputCompositeIso_map {S : Type u} (f : Y ⟶ X) (p : Z ⟶ Y)
    (q : Z ⟶ X) (hp : p ≫ f = q) (C : S → X.Modules) (L : S → Y.Modules)
    (e : ∀ s, (Scheme.Modules.pullback f).obj (C s) ≅ L s) (Γ : List S) :
    (moduleCompositionIso f p q hp (polynomialInputModule C Γ)).inv ≫
        (Scheme.Modules.pullback p).map
          ((inputBaseIso f C Γ).hom ≫ polynomialInputModuleMap (fun s => (e s).hom) Γ) ≫
        (inputBaseIso p L Γ).hom =
      (inputBaseIso q C Γ).hom ≫
        polynomialInputModuleMap (fun s => (compositeCarrierIso f p q hp C L e s).hom) Γ := by
  subst q
  simp only [moduleCompositionIso, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.trans_inv, Iso.app_inv, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  apply (cancel_epi (inputBaseIso (p ≫ f) C Γ).inv).mp
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply Sigma.hom_ext
  intro a
  simp only [Category.assoc, inputBaseIso, PreservesCoproduct.inv_hom,
    ι_comp_sigmaComparison_assoc, Functor.map_comp]
  have hn := (Scheme.Modules.pullbackComp p f).inv.naturality
    (Sigma.ι (fun a : (Σ s, Var Γ s) => C a.1) a)
  change (Scheme.Modules.pullback (p ≫ f)).map
      (Sigma.ι (fun b : (Σ s, Var Γ s) => C b.1) a) ≫
      (Scheme.Modules.pullbackComp p f).inv.app (polynomialInputModule C Γ) =
    (Scheme.Modules.pullbackComp p f).inv.app (C a.1) ≫
      (Scheme.Modules.pullback p).map ((Scheme.Modules.pullback f).map
        (Sigma.ι (fun b : (Σ s, Var Γ s) => C b.1) a)) at hn
  rw [reassoc_of% hn, ← (Scheme.Modules.pullback p).map_comp_assoc,
    inputBaseIso_inclusion, ← (Scheme.Modules.pullback p).map_comp_assoc]
  rw [polynomialInputModuleMap, Sigma.ι_map, (Scheme.Modules.pullback p).map_comp]
  rw [Category.assoc, inputBaseIso_inclusion p L Γ a]
  simp only [polynomialInputModuleMap, Sigma.ι_map, compositeCarrierIso,
    moduleCompositionIso, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.trans_inv,
    Iso.app_inv, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.assoc]

/-- Normalizing a local operation at a composite is conjugation by its actual carrier counit. -/
private theorem normalizedPrimitive_atComposite {S : Type u} (f : Y ⟶ X) (p : Z ⟶ Y)
    (q : Z ⟶ X) (hp : p ≫ f = q) (C : S → X.Modules) (L : S → Y.Modules)
    (e : ∀ s, (Scheme.Modules.pullback f).obj (C s) ≅ L s) (Γ : List S) (t : S)
    (η : SheafNaturalMap (polynomialInputModule L Γ) (L t)) :
    polynomialOperationAtComposite f p q hp (polynomialInputModule C Γ) (C t)
        (((SheafNaturalMap.ofModuleHom
          ((inputBaseIso f C Γ).hom ≫ polynomialInputModuleMap (fun s => (e s).hom) Γ)).comp η).comp
            (SheafNaturalMap.ofModuleHom (e t).inv)) =
      ((SheafNaturalMap.ofModuleHom ((inputBaseIso q C Γ).hom ≫
          polynomialInputModuleMap (fun s => (compositeCarrierIso f p q hp C L e s).hom) Γ)).comp
        ((SheafNaturalMap.ofModuleHom (inputBaseIso p L Γ).inv).comp (η.pullback p))).comp
          (SheafNaturalMap.ofModuleHom (compositeCarrierIso f p q hp C L e t).inv) := by
  have hi : (moduleCompositionIso f p q hp (polynomialInputModule C Γ)).inv ≫
      (Scheme.Modules.pullback p).map
        ((inputBaseIso f C Γ).hom ≫ polynomialInputModuleMap (fun s => (e s).hom) Γ) =
    (inputBaseIso q C Γ).hom ≫
      polynomialInputModuleMap (fun s => (compositeCarrierIso f p q hp C L e s).hom) Γ ≫
      (inputBaseIso p L Γ).inv := by
    apply (cancel_mono (inputBaseIso p L Γ).hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      inputCompositeIso_map f p q hp C L e Γ
  unfold polynomialOperationAtComposite
  simp only [SheafNaturalMap.comp_pullback, SheafNaturalMap.ofModuleHom_pullback]
  apply SheafNaturalMap.ext
  intro W h x
  change (η.pullback p).app W h
      ((x ≫ (Scheme.Modules.pullback h).map (moduleCompositionIso f p q hp (polynomialInputModule C Γ)).inv) ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback p).map
          ((inputBaseIso f C Γ).hom ≫ polynomialInputModuleMap (fun s => (e s).hom) Γ))) ≫
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback p).map (e t).inv) ≫
      (Scheme.Modules.pullback h).map (moduleCompositionIso f p q hp (C t)).hom =
    (η.pullback p).app W h
      ((x ≫ (Scheme.Modules.pullback h).map ((inputBaseIso q C Γ).hom ≫
        polynomialInputModuleMap (fun s => (compositeCarrierIso f p q hp C L e s).hom) Γ)) ≫
        (Scheme.Modules.pullback h).map (inputBaseIso p L Γ).inv) ≫
      (Scheme.Modules.pullback h).map (compositeCarrierIso f p q hp C L e t).inv
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
  rw [hi]
  rfl

/-- A primitive-preserving transition gives equality of the operations conjugated to the same carriers. -/
private theorem conjugatedPrimitive_eq {S : Type u} {C A B : S → X.Modules}
    (e : ∀ s, C s ≅ A s) (f : ∀ s, C s ≅ B s) (H : ∀ s, A s ⟶ B s)
    (comm : ∀ s, (e s).hom ≫ H s = (f s).hom) (Γ : List S) (t : S)
    {P : X.Modules} (p : P ⟶ polynomialInputModule C Γ)
    (a : SheafNaturalMap (polynomialInputModule A Γ) (A t))
    (b : SheafNaturalMap (polynomialInputModule B Γ) (B t))
    (preserves : a.comp (SheafNaturalMap.ofModuleHom (H t)) =
      (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap H Γ)).comp b) :
    ((SheafNaturalMap.ofModuleHom (p ≫ polynomialInputModuleMap (fun s => (e s).hom) Γ)).comp a).comp
        (SheafNaturalMap.ofModuleHom (e t).inv) =
      ((SheafNaturalMap.ofModuleHom (p ≫ polynomialInputModuleMap (fun s => (f s).hom) Γ)).comp b).comp
        (SheafNaturalMap.ofModuleHom (f t).inv) := by
  have ho : (e t).inv ≫ (f t).hom = H t := by
    rw [← comm t]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hi : polynomialInputModuleMap (fun s => (e s).hom) Γ ≫ polynomialInputModuleMap H Γ =
      polynomialInputModuleMap (fun s => (f s).hom) Γ := by
    rw [← polynomialInputModuleMap_comp]
    exact congrArg (fun k => polynomialInputModuleMap k Γ) (funext comm)
  apply SheafNaturalMap.ext
  intro W q x
  apply (cancel_mono ((Scheme.Modules.pullback q).map (f t).hom)).mp
  have h := congrArg (fun ζ : SheafNaturalMap (polynomialInputModule A Γ) (B t) =>
    ζ.app W q (x ≫ (Scheme.Modules.pullback q).map
      (p ≫ polynomialInputModuleMap (fun s => (e s).hom) Γ))) preserves
  change (a.app W q (x ≫ (Scheme.Modules.pullback q).map
      (p ≫ polynomialInputModuleMap (fun s => (e s).hom) Γ)) ≫
      (Scheme.Modules.pullback q).map (e t).inv) ≫
      (Scheme.Modules.pullback q).map (f t).hom =
    (b.app W q (x ≫ (Scheme.Modules.pullback q).map
      (p ≫ polynomialInputModuleMap (fun s => (f s).hom) Γ)) ≫
      (Scheme.Modules.pullback q).map (f t).inv) ≫
      (Scheme.Modules.pullback q).map (f t).hom
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id, ho]
  simpa only [SheafNaturalMap.comp, SheafNaturalMap.ofModuleHom, Category.assoc,
    ← CategoryTheory.Functor.map_comp, hi] using h

/-- The inverse equality comparison is the forward comparison for the reverse equality on any module. -/
private theorem pullbackCongr_inv_app {X Y : Scheme.{u}} {f g : Y ⟶ X}
    (h : f = g) (M : X.Modules) :
    (Scheme.Modules.pullbackCongr h).inv.app M =
      (Scheme.Modules.pullbackCongr h.symm).hom.app M := by
  cases h
  rfl

/-- The pair of equal-composite comparisons has its native four-factor readout before any descended carrier is supplied. -/
private theorem moduleCompositionIso_hom_inv {X Y Z W : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ X) (p : W ⟶ Y) (r : W ⟶ Z) (q : W ⟶ X)
    (hp : p ≫ f = q) (hr : r ≫ g = q) (M : X.Modules) :
    (moduleCompositionIso f p q hp M).hom ≫ (moduleCompositionIso g r q hr M).inv =
      ((Scheme.Modules.pullbackComp p f).hom.app M ≫
        (Scheme.Modules.pullbackCongr hp).hom.app M) ≫
      ((Scheme.Modules.pullbackCongr hr.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp r g).inv.app M) := by
  simp only [moduleCompositionIso, Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
    pullbackCongr_inv_app]

/-- The actual descended finite-input counit has the native coproduct comparison and sortwise counit as its hom. -/
private theorem descendedPolynomialInputIso_hom {S : Type u} {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (rank : S → ℕ)
    (data : S → FppfModuleDescentData cover)
    (localRanks : ∀ s i, IsFiniteLocallyFreeOfRank ((data s).obj i).obj (rank s))
    (Γ : List S) (i : cover.I₀) :
    (descendedPolynomialInputIso cover rank data localRanks Γ i).hom =
      (inputBaseIso (cover.f i) (descendedPolynomialCarrier cover rank data localRanks) Γ).hom ≫
        polynomialInputModuleMap
          (fun s => (descendedPolynomialCarrierIso cover rank data localRanks i s).hom) Γ := rfl

section EquationalModels

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)

/-- The original sortwise module descent data obtained by the actual strong transformation. -/
private abbrev carrierData := polynomialCarrierDescentData (equationTheory E) rank d cover D

/-- The local models supply the actual prescribed-rank proofs for the carrier inverse. -/
private theorem carrierData_rank (s : sig.SortType) (i : cover.I₀) :
    IsFiniteLocallyFreeOfRank ((carrierData E rank d cover D s).obj i).obj (rank s) :=
  polynomialCarrierDescentData_rank (equationTheory E) rank d cover D s i

/-- The actual global carrier at each original sort, supplied by effective module descent. -/
def polynomialDescendedCarrier (s : sig.SortType) : X.Modules :=
  descendedPolynomialCarrier cover rank (carrierData E rank d cover D)
    (carrierData_rank E rank d cover D) s

/-- The original prescribed rank holds for every recovered carrier, including rank zero. -/
theorem polynomialDescendedCarrier_rank (s : sig.SortType) :
    IsFiniteLocallyFreeOfRank (polynomialDescendedCarrier E rank d cover D s) (rank s) :=
  descendedPolynomialCarrier_rank cover rank (carrierData E rank d cover D)
    (carrierData_rank E rank d cover D) s

/-- The module counit identifies the recovered carrier with the whole original local carrier. -/
def polynomialDescendedLocalCarrierIso (i : cover.I₀) (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f i)).obj (polynomialDescendedCarrier E rank d cover D s) ≅
      (D.obj i).str.carrier s :=
  descendedPolynomialCarrierIso cover rank (carrierData E rank d cover D)
    (carrierData_rank E rank d cover D) i s

/-- The corresponding finite input counit retains all original typed argument positions. -/
private def polynomialDescendedLocalInputIso (Γ : List sig.SortType) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).obj
        (polynomialInputModule (polynomialDescendedCarrier E rank d cover D) Γ) ≅
      polynomialInputModule (D.obj i).str.carrier Γ :=
  descendedPolynomialInputIso cover rank (carrierData E rank d cover D)
    (carrierData_rank E rank d cover D) Γ i

/-- The recovered carrier counits retain the original transition square with the native composite comparisons. -/
theorem polynomialDescendedLocalCarrierIso_comm {Y : Scheme.{u}}
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (s : sig.SortType) :
    (Scheme.Modules.pullback p).map (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom ≫
        (D.hom q p r hp hr).onSort s =
      ((moduleCompositionIso (cover.f i) p q hp (polynomialDescendedCarrier E rank d cover D s)).hom ≫
        (moduleCompositionIso (cover.f j) r q hr (polynomialDescendedCarrier E rank d cover D s)).inv) ≫
          (Scheme.Modules.pullback r).map (polynomialDescendedLocalCarrierIso E rank d cover D j s).hom := by
  rw [moduleCompositionIso_hom_inv (cover.f i) (cover.f j) p r q hp hr
    (polynomialDescendedCarrier E rank d cover D s)]
  have h := descendedPolynomialCarrierIso_comm cover rank (carrierData E rank d cover D)
    (carrierData_rank E rank d cover D) q p r hp hr s
  dsimp only [carrierData] at h
  rw [polynomialCarrierDescentData_hom (equationTheory E) rank d cover D q p r hp hr s] at h
  simpa only [polynomialDescendedCarrier, polynomialDescendedLocalCarrierIso] using h

/-- The original module counit makes every composite carrier identification commute with the given transition. -/
private theorem polynomialCompositeCarrier_comm {Y : Scheme.{u}}
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (s : sig.SortType) :
    (compositeCarrierIso (cover.f i) p q hp (polynomialDescendedCarrier E rank d cover D)
      (D.obj i).str.carrier (polynomialDescendedLocalCarrierIso E rank d cover D i) s).hom ≫
        (D.hom q p r hp hr).onSort s =
      (compositeCarrierIso (cover.f j) r q hr (polynomialDescendedCarrier E rank d cover D)
        (D.obj j).str.carrier (polynomialDescendedLocalCarrierIso E rank d cover D j) s).hom := by
  have h := polynomialDescendedLocalCarrierIso_comm E rank d cover D q p r hp hr s
  dsimp only [compositeCarrierIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, h]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The normalized local primitive reads its actual finite-input and output counits without unfolding the model datum. -/
private theorem polynomialOperationOnDescendedCarriers_eq (Γ : List sig.SortType) (t : sig.SortType)
    (η : ∀ i, SheafNaturalMap (polynomialInputModule (D.obj i).str.carrier Γ) ((D.obj i).str.carrier t))
    (i : cover.I₀) :
    polynomialOperationOnDescendedCarriers cover rank (carrierData E rank d cover D)
        (carrierData_rank E rank d cover D) Γ t η i =
      (((SheafNaturalMap.ofModuleHom
        ((inputBaseIso (cover.f i) (polynomialDescendedCarrier E rank d cover D) Γ).hom ≫
          polynomialInputModuleMap
            (fun s => (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom) Γ)).comp
              (η i)).comp
                (SheafNaturalMap.ofModuleHom (polynomialDescendedLocalCarrierIso E rank d cover D i t).inv)) := by
  unfold polynomialOperationOnDescendedCarriers
  rw [descendedPolynomialInputIso_hom]
  simp only [polynomialDescendedCarrier, polynomialDescendedLocalCarrierIso]
  rfl

/-- Actual primitive transition squares generate compatibility of the normalized independent operations. -/
private theorem polynomialPrimitive_compatible (Γ : List sig.SortType) (t : sig.SortType)
    (η : ∀ i, SheafNaturalMap (polynomialInputModule (D.obj i).str.carrier Γ) ((D.obj i).str.carrier t))
    (preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      ((SheafNaturalMap.ofModuleHom (inputBaseIso p (D.obj i).str.carrier Γ).inv).comp
          ((η i).pullback p)).comp (SheafNaturalMap.ofModuleHom ((D.hom q p r hp hr).onSort t)) =
        (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap ((D.hom q p r hp hr).onSort) Γ)).comp
          ((SheafNaturalMap.ofModuleHom (inputBaseIso r (D.obj j).str.carrier Γ).inv).comp
            ((η j).pullback r))) :
    ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      polynomialOperationAtComposite (cover.f i) p q hp
          (polynomialInputModule (polynomialDescendedCarrier E rank d cover D) Γ)
          (polynomialDescendedCarrier E rank d cover D t)
          (polynomialOperationOnDescendedCarriers cover rank (carrierData E rank d cover D)
            (carrierData_rank E rank d cover D) Γ t η i) =
        polynomialOperationAtComposite (cover.f j) r q hr
          (polynomialInputModule (polynomialDescendedCarrier E rank d cover D) Γ)
          (polynomialDescendedCarrier E rank d cover D t)
          (polynomialOperationOnDescendedCarriers cover rank (carrierData E rank d cover D)
            (carrierData_rank E rank d cover D) Γ t η j) := by
  intro Y q i j p r hp hr
  rw [polynomialOperationOnDescendedCarriers_eq E rank d cover D Γ t η i,
    polynomialOperationOnDescendedCarriers_eq E rank d cover D Γ t η j]
  rw [normalizedPrimitive_atComposite, normalizedPrimitive_atComposite]
  exact conjugatedPrimitive_eq _ _ ((D.hom q p r hp hr).onSort)
    (polynomialCompositeCarrier_comm E rank d cover D q p r hp hr) Γ t _ _ _
    (preserves q p r hp hr)

/-- Descend one original total primitive using its actual local transition square. -/
private theorem polynomialTotal_exists (op : sig.Total) :
    ∃ η : SheafNaturalMap
        (polynomialInputModule (polynomialDescendedCarrier E rank d cover D) (sig.totalArity op).inputs)
        (polynomialDescendedCarrier E rank d cover D (sig.totalArity op).output),
      HasSheafDegreeLE _ _ (d.total op) η ∧ ∀ i,
        ((SheafNaturalMap.ofModuleHom
          (polynomialDescendedLocalInputIso E rank d cover D (sig.totalArity op).inputs i).inv).comp
            (η.pullback (cover.f i))).comp (SheafNaturalMap.ofModuleHom
              (polynomialDescendedLocalCarrierIso E rank d cover D i (sig.totalArity op).output).hom) =
          (D.obj i).str.total op := by
  apply exists_descendedPolynomialPrimitive cover rank (carrierData E rank d cover D)
    (carrierData_rank E rank d cover D) (sig.totalArity op).inputs (sig.totalArity op).output
    (d.total op) (fun i => (D.obj i).str.total op) (fun i => (D.obj i).bounded.1 op)
  apply polynomialPrimitive_compatible E rank d cover D
  intro Y q i j p r hp hr
  exact (D.hom q p r hp hr).total_naturalMap_square op

/-- Descend one original quantity with its own declared typed arity and output sort. -/
private theorem polynomialQuantity_exists (op : sig.Quantity) :
    ∃ η : SheafNaturalMap
        (polynomialInputModule (polynomialDescendedCarrier E rank d cover D) (sig.quantityArity op).inputs)
        (polynomialDescendedCarrier E rank d cover D (sig.quantityArity op).output),
      HasSheafDegreeLE _ _ (d.quantity op) η ∧ ∀ i,
        ((SheafNaturalMap.ofModuleHom
          (polynomialDescendedLocalInputIso E rank d cover D (sig.quantityArity op).inputs i).inv).comp
            (η.pullback (cover.f i))).comp (SheafNaturalMap.ofModuleHom
              (polynomialDescendedLocalCarrierIso E rank d cover D i (sig.quantityArity op).output).hom) =
          (D.obj i).str.quantity op := by
  apply exists_descendedPolynomialPrimitive cover rank (carrierData E rank d cover D)
    (carrierData_rank E rank d cover D) (sig.quantityArity op).inputs (sig.quantityArity op).output
    (d.quantity op) (fun i => (D.obj i).str.quantity op) (fun i => (D.obj i).bounded.2 op)
  apply polynomialPrimitive_compatible E rank d cover D
  intro Y q i j p r hp hr
  exact (D.hom q p r hp hr).quantity_naturalMap_square op

/-- The independent recovered structure retains the descended carriers and all original bounded primitives. -/
def polynomialDescendedStructure : SheafPolynomialStructure X sig where
  carrier := polynomialDescendedCarrier E rank d cover D
  total op := (polynomialTotal_exists E rank d cover D op).choose
  quantity op := (polynomialQuantity_exists E rank d cover D op).choose

/-- Its degree bounds are generated by actual primitive descent, rather than supplied as an extra premise. -/
theorem polynomialDescendedStructure_bounded :
    (polynomialDescendedStructure E rank d cover D).HasDegreeBounds d :=
  ⟨fun op => (polynomialTotal_exists E rank d cover D op).choose_spec.1,
    fun op => (polynomialQuantity_exists E rank d cover D op).choose_spec.1⟩

/-- The recovered local operation gives its original primitive square after cancelling the input counit. -/
private theorem recoveredPrimitive_square {P A B F G : Y.Modules}
    (beta : P ≅ A) (input : A ≅ B) (output : F ≅ G)
    (η : SheafNaturalMap P F) (ζ : SheafNaturalMap B G)
    (recovers : ((SheafNaturalMap.ofModuleHom (beta ≪≫ input).inv).comp η).comp
      (SheafNaturalMap.ofModuleHom output.hom) = ζ) :
    ((SheafNaturalMap.ofModuleHom beta.inv).comp η).comp (SheafNaturalMap.ofModuleHom output.hom) =
      (SheafNaturalMap.ofModuleHom input.hom).comp ζ := by
  have hi : input.hom ≫ (beta ≪≫ input).inv = beta.inv := by
    simp only [Iso.trans_inv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← recovers]
  apply SheafNaturalMap.ext
  intro W q x
  change η.app W q (x ≫ (Scheme.Modules.pullback q).map beta.inv) ≫
      (Scheme.Modules.pullback q).map output.hom =
    η.app W q ((x ≫ (Scheme.Modules.pullback q).map input.hom) ≫
      (Scheme.Modules.pullback q).map (beta ≪≫ input).inv) ≫
      (Scheme.Modules.pullback q).map output.hom
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hi]

/-- Every original total primitive is recovered as a whole actual natural-map square. -/
theorem polynomialDescended_total_square (i : cover.I₀) (op : sig.Total) :
    (((polynomialDescendedStructure E rank d cover D).pullback (cover.f i)).total op).comp
        (SheafNaturalMap.ofModuleHom
          (polynomialDescendedLocalCarrierIso E rank d cover D i (sig.totalArity op).output).hom) =
      (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap
        (fun s => (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom)
          (sig.totalArity op).inputs)).comp ((D.obj i).str.total op) :=
  recoveredPrimitive_square
    (inputBaseIso (cover.f i) (polynomialDescendedCarrier E rank d cover D) (sig.totalArity op).inputs)
    (Limits.Sigma.mapIso (fun a : (Σ s, Var (sig.totalArity op).inputs s) =>
      polynomialDescendedLocalCarrierIso E rank d cover D i a.1))
    (polynomialDescendedLocalCarrierIso E rank d cover D i (sig.totalArity op).output)
    ((polynomialTotal_exists E rank d cover D op).choose.pullback (cover.f i))
    ((D.obj i).str.total op) ((polynomialTotal_exists E rank d cover D op).choose_spec.2 i)

/-- Every original marked quantity retains its own whole natural-map recovery square. -/
theorem polynomialDescended_quantity_square (i : cover.I₀) (op : sig.Quantity) :
    (((polynomialDescendedStructure E rank d cover D).pullback (cover.f i)).quantity op).comp
        (SheafNaturalMap.ofModuleHom
          (polynomialDescendedLocalCarrierIso E rank d cover D i (sig.quantityArity op).output).hom) =
      (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap
        (fun s => (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom)
          (sig.quantityArity op).inputs)).comp ((D.obj i).str.quantity op) :=
  recoveredPrimitive_square
    (inputBaseIso (cover.f i) (polynomialDescendedCarrier E rank d cover D) (sig.quantityArity op).inputs)
    (Limits.Sigma.mapIso (fun a : (Σ s, Var (sig.quantityArity op).inputs s) =>
      polynomialDescendedLocalCarrierIso E rank d cover D i a.1))
    (polynomialDescendedLocalCarrierIso E rank d cover D i (sig.quantityArity op).output)
    ((polynomialQuantity_exists E rank d cover D op).choose.pullback (cover.f i))
    ((D.obj i).str.quantity op) ((polynomialQuantity_exists E rank d cover D op).choose_spec.2 i)

/-- Encoding original typed assignments commutes with every actual input module map. -/
private theorem inputEncoding_map {S : Type u} {C F : S → Y.Modules}
    (H : ∀ s, C s ⟶ F s) (Γ : List S) {W : Scheme.{u}} (q : W ⟶ Y)
    (xs : Assignment (fun s => ModulePoint (C s) q) Γ) :
    (polynomialInputPointEquiv C Γ q).symm xs ≫
        (Scheme.Modules.pullback q).map (polynomialInputModuleMap H Γ) =
      (polynomialInputPointEquiv F Γ q).symm
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (H s))) := by
  apply (polynomialInputPointEquiv F Γ q).injective
  rw [polynomialInputPointEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Assignment.ext
  intro s v
  rfl

/-- Actual whole primitive squares construct the native Part I structure map before any Law is assumed. -/
private def nativeStructureMapOfSquares (A B : SheafPolynomialStructure Y sig)
    (H : ∀ s, A.carrier s ⟶ B.carrier s)
    (totals : ∀ op, (A.total op).comp (SheafNaturalMap.ofModuleHom (H _)) =
      (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap H (sig.totalArity op).inputs)).comp (B.total op))
    (quantities : ∀ op, (A.quantity op).comp (SheafNaturalMap.ofModuleHom (H _)) =
      (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap H (sig.quantityArity op).inputs)).comp (B.quantity op))
    (W : Scheme.{u}) (q : W ⟶ Y) : StructureMap (A.toStructure W q) (B.toStructure W q) where
  onSort s x := x ≫ (Scheme.Modules.pullback q).map (H s)
  total_comm op xs := by
    have h := congrArg (fun η : SheafNaturalMap (polynomialInputModule A.carrier (sig.totalArity op).inputs)
      (B.carrier (sig.totalArity op).output) =>
        η.app W q ((polynomialInputPointEquiv A.carrier _ q).symm xs)) (totals op)
    change (A.total op).app W q ((polynomialInputPointEquiv A.carrier _ q).symm xs) ≫ _ =
      (B.total op).app W q (((polynomialInputPointEquiv A.carrier _ q).symm xs) ≫
        (Scheme.Modules.pullback q).map (polynomialInputModuleMap H _)) at h
    rw [inputEncoding_map] at h
    exact h
  quantity_comm op xs := by
    have h := congrArg (fun η : SheafNaturalMap (polynomialInputModule A.carrier (sig.quantityArity op).inputs)
      (B.carrier (sig.quantityArity op).output) =>
        η.app W q ((polynomialInputPointEquiv A.carrier _ q).symm xs)) (quantities op)
    change (A.quantity op).app W q ((polynomialInputPointEquiv A.carrier _ q).symm xs) ≫ _ =
      (B.quantity op).app W q (((polynomialInputPointEquiv A.carrier _ q).symm xs) ≫
        (Scheme.Modules.pullback q).map (polynomialInputModuleMap H _)) at h
    rw [inputEncoding_map] at h
    exact h
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- The actual pulled carrier iso induces an equivalence on its original module-valued points. -/
private def nativePointIso {A B : Y.Modules} (e : A ≅ B) (W : Scheme.{u}) (q : W ⟶ Y) :
    ModulePoint A q ≃ ModulePoint B q where
  toFun x := x ≫ (Scheme.Modules.pullback q).map e.hom
  invFun x := x ≫ (Scheme.Modules.pullback q).map e.inv
  left_inv x := by
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
  right_inv x := by
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- The original local structures are recovered on every actual test before global Laws are imposed. -/
def polynomialDescendedTestStructureIso (i : cover.I₀) (W : Scheme.{u}) (q : W ⟶ cover.X i) :
    ((polynomialDescendedStructure E rank d cover D).pullback (cover.f i)).toStructure W q ≅
      (D.obj i).str.toStructure W q := by
  let A : SheafPolynomialStructure (cover.X i) sig :=
    (polynomialDescendedStructure E rank d cover D).pullback (cover.f i)
  let B : SheafPolynomialStructure (cover.X i) sig := (D.obj i).str
  let H : ∀ s, A.carrier s ⟶ B.carrier s :=
    fun s => (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom
  let F : StructureMap (A.toStructure W q) (B.toStructure W q) :=
    nativeStructureMapOfSquares A B H
      (polynomialDescended_total_square E rank d cover D i)
      (polynomialDescended_quantity_square E rank d cover D i) W q
  have bijective (s : sig.SortType) : Function.Bijective (F.onSort s) := by
    exact (nativePointIso (polynomialDescendedLocalCarrierIso E rank d cover D i s) W q).bijective
  exact F.iso_of_bijective_reflects bijective
    (fun r => False.elim (isEmptyElim r)) (fun p => False.elim (isEmptyElim p))

/-- The original unconditional equations follow from the actual recovered local models and fppf reflection. -/
private theorem polynomialDescendedStructure_holds (W : Scheme.{u}) (q : W ⟶ X) :
    (equationTheory E).Holds ((polynomialDescendedStructure E rank d cover D).toStructure W q) := by
  intro l
  apply (polynomialDescendedStructure E rank d cover D).equation_holds_of_fppf
    (fun s => (polynomialDescendedCarrier_rank E rank d cover D s).1.quasiCoherent) cover (E l) ?_ W q
  intro i V p
  exact Structure.law_holds_of_iso
    ((polynomialDescendedStructure E rank d cover D).pullbackTestStructureIso (cover.f i) V p)
    (Structure.law_holds_of_iso (polynomialDescendedTestStructureIso E rank d cover D i V p).symm
      ((D.obj i).holds V p l))

/-- Every original equational polynomial datum supplies a global model with the original rank and bound. -/
def polynomialDescendedModel : SheafPolynomialModel X (equationTheory E) rank d where
  str := polynomialDescendedStructure E rank d cover D
  carrierRank := polynomialDescendedCarrier_rank E rank d cover D
  bounded := polynomialDescendedStructure_bounded E rank d cover D
  holds := polynomialDescendedStructure_holds E rank d cover D

/-- The actual local model arrow retains the module counit and every whole primitive square. -/
def polynomialDescendedLocalHom (i : cover.I₀) :
    SheafPolynomialHom ((polynomialDescendedModel E rank d cover D).pullback (cover.f i)) (D.obj i) :=
  SheafPolynomialHom.ofPrimitiveSquares
    (fun s => (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom)
    (polynomialDescended_total_square E rank d cover D i)
    (polynomialDescended_quantity_square E rank d cover D i)

/-- Each original local model is recovered by an actual isomorphism whose inverse also preserves primitives. -/
def polynomialDescendedLocalModelIso (i : cover.I₀) :
    (polynomialDescendedModel E rank d cover D).pullback (cover.f i) ≅ D.obj i :=
  SheafPolynomialHom.isoOfCarrierIso (polynomialDescendedLocalHom E rank d cover D i)
    (polynomialDescendedLocalCarrierIso E rank d cover D i) (fun _ => rfl)

/-- The local recovering model isomorphism retains its exact original carrier counit. -/
@[simp] theorem polynomialDescendedLocalModelIso_onSort (i : cover.I₀) (s : sig.SortType) :
    (polynomialDescendedLocalModelIso E rank d cover D i).hom.onSort s =
      (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom := rfl

/-- Its inverse retains the corresponding original inverse module counit. -/
@[simp] theorem polynomialDescendedLocalModelIso_inv_onSort (i : cover.I₀) (s : sig.SortType) :
    (polynomialDescendedLocalModelIso E rank d cover D i).inv.onSort s =
      (polynomialDescendedLocalCarrierIso E rank d cover D i s).inv := rfl

end EquationalModels

end SHIGURE.PolynomialRealizations
