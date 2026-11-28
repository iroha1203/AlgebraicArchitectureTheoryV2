import Formal.SHIGURE.Part2.MinimalScheme.WordMaps
import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections
import Formal.SHIGURE.Part2.Schemes.ConstantRank
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Formal.SHIGURE.Part2.MinimalRing.Systems
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Sections of actual word sheaves

These comparison maps support the affine reduction of Lemma 23.8. Products
are compared by evaluation, and finite coproducts by their actual biproduct
isomorphism. Thus the comparisons retain the specified word components.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.Minimal SHIGURE.SchemeDescent
open scoped DirectSum

noncomputable section

universe u

variable {X : Scheme.{u}}

private instance moduleHasBiproduct {J : Type u} [Finite J] (F : J → X.Modules) :
    HasBiproduct F := HasBiproduct.of_hasProduct F

/-- Evaluation identifies sections of the actual sheaf product with the product of section modules. -/
def productSectionsEquiv (U : X.Opens) {J : Type u} (F : J → X.Modules) :
    (∏ᶜ F).val.obj (op U) ≃ₗ[Γ(X, U)] (∀ j, (F j).val.obj (op U)) :=
  SchemeDescent.productSectionsEquiv U F

/-- The product comparison reads precisely the actual sheaf projection. -/
theorem productSectionsEquiv_apply (U : X.Opens) {J : Type u} (F : J → X.Modules)
    (x : (∏ᶜ F).val.obj (op U)) (j : J) :
    productSectionsEquiv U F x j = (Pi.π F j).val.app (op U) x :=
  SchemeDescent.productSectionsEquiv_apply U F x j

/-- Finite coproducts of actual sheaves have the expected product of section modules.
The comparison uses the canonical biproduct and retains every named summand. -/
def finiteCoproductSectionsEquiv (U : X.Opens) {J : Type u} [Finite J]
    (F : J → X.Modules) :
    (∐ F).val.obj (op U) ≃ₗ[Γ(X, U)] (∀ j, (F j).val.obj (op U)) :=
  SchemeDescent.finiteCoproductSectionsEquiv U F

/-- Sections of the prescribed finite free sheaf use its actual standard finite coordinates. -/
def freeModuleSectionsEquivOnOpen (X : Scheme.{u}) (U : X.Opens) (n : ℕ) :
    (freeModule X n).val.obj (op U) ≃ₗ[Γ(X, U)] (Fin n → Γ(X, U)) :=
  SchemeDescent.freeModuleSheafSectionsEquiv X U n

/-- Surjectivity of actual section maps on affine opens detects a sheaf epimorphism.
The target sheaf condition extends equality from the affine basis to every open. -/
theorem epi_of_affineSections_surjective {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U : X.affineOpens, Function.Surjective ((f.val.app (op U.1)).hom)) : Epi f := by
  constructor
  intro P g k hgk
  apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext N.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj P)
    (show TopologicalSpace.Opens.IsBasis (Set.range (fun U : X.affineOpens => U.1)) by
      simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using X.isBasis_affineOpens)
  intro U
  ext y
  obtain ⟨x, rfl⟩ := h U y
  exact congrArg (fun m : M ⟶ P => m.val.app (op U.1) x) hgk

/-- On a spectrum, global sections preserve coproducts of sheaves with actual tilde presentations. -/
theorem isIso_sigmaComparison_moduleSpecΓFunctor (R : CommRingCat.{u}) {J : Type u}
    (D : J → (Spec R).Modules) (hD : ∀ j, (tilde.functor R).essImage (D j)) :
    IsIso (sigmaComparison moduleSpecΓFunctor D) := by
  let G := moduleSpecΓFunctor (R := R)
  let T := tilde.functor R
  letI : ∀ j, IsIso (D j).fromTildeΓ := fun j => isIso_fromTildeΓ_iff.mpr (hD j)
  let e : T.obj (∐ fun j => G.obj (D j)) ≅ ∐ D :=
    (asIso (sigmaComparison T (fun j => G.obj (D j)))).symm ≪≫
      Sigma.mapIso (fun j => asIso (D j).fromTildeΓ)
  letI : IsIso (∐ D).fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ⟨_, ⟨e⟩⟩
  have comm : T.map (sigmaComparison G D) ≫ (∐ D).fromTildeΓ = e.hom := by
    apply (cancel_epi (sigmaComparison T (fun j => G.obj (D j)))).1
    change sigmaComparison T (fun j => G.obj (D j)) ≫ T.map (sigmaComparison G D) ≫
      (∐ D).fromTildeΓ =
        sigmaComparison T (fun j => G.obj (D j)) ≫
          ((asIso (sigmaComparison T (fun j => G.obj (D j)))).inv ≫
            (Sigma.mapIso (fun j => asIso (D j).fromTildeΓ)).hom)
    simp only [asIso_inv, IsIso.hom_inv_id_assoc]
    apply Sigma.hom_ext
    intro j
    rw [ι_comp_sigmaComparison_assoc, ← T.map_comp_assoc, ι_comp_sigmaComparison]
    change T.map (G.map (Sigma.ι D j)) ≫ (∐ D).fromTildeΓ =
      Sigma.ι (fun j => T.obj (G.obj (D j))) j ≫
        Limits.Sigma.map (fun j => (D j).fromTildeΓ)
    rw [Sigma.ι_map]
    exact Scheme.Modules.fromTildeΓNatTrans.naturality (Sigma.ι D j)
  have heq : T.map (sigmaComparison G D) = e.hom ≫ inv (∐ D).fromTildeΓ := by
    apply (cancel_mono (∐ D).fromTildeΓ).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, comm]
  letI : IsIso (T.map (sigmaComparison G D)) := by rw [heq]; infer_instance
  exact isIso_of_reflects_iso (sigmaComparison G D) T

/-- Coproducts of quasi-coherent sheaves have the tilde coproduct presentations on every affine chart. -/
theorem coproduct_quasiCoherent {J : Type u} (D : J → X.Modules)
    (hD : ∀ j, IsQuasiCoherentModule (D j)) : IsQuasiCoherentModule (∐ D) := by
  intro U
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  let T := tilde.functor Γ(X, U.1)
  letI : ∀ j, IsIso (F.obj (D j)).fromTildeΓ :=
    fun j => isIso_fromTildeΓ_iff.mpr (hD j U)
  refine ⟨∐ fun j => G.obj (F.obj (D j)), ⟨?_⟩⟩
  exact (asIso (sigmaComparison T (fun j => G.obj (F.obj (D j))))).symm ≪≫
    Sigma.mapIso (fun j => asIso (F.obj (D j)).fromTildeΓ) ≪≫
      asIso (sigmaComparison F D)

/-- Actual affine sections preserve coproducts of quasi-coherent sheaves, on their named summands. -/
theorem isIso_sigmaComparison_affineSections (U : X.affineOpens) {J : Type u}
    (D : J → X.Modules) (hD : ∀ j, IsQuasiCoherentModule (D j)) :
    IsIso (sigmaComparison (SheafOfModules.evaluation X.ringCatSheaf (op U.1)) D) := by
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  let E : X.Modules ⥤ ModuleCat Γ(X, U.1) := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : IsIso (sigmaComparison G (fun j => F.obj (D j))) :=
    isIso_sigmaComparison_moduleSpecΓFunctor Γ(X, U.1) (fun j => F.obj (D j)) (fun j => hD j U)
  letI : PreservesColimit (Discrete.functor (fun j => F.obj (D j))) G :=
    PreservesCoproduct.of_iso_comparison G (fun j => F.obj (D j))
  let eD : Discrete.functor (fun j => F.obj (D j)) ≅ Discrete.functor D ⋙ F :=
    Discrete.natIso (fun _ => Iso.refl _)
  letI : PreservesColimit (Discrete.functor D ⋙ F) G := preservesColimit_of_iso_diagram G eD
  letI : PreservesColimit (Discrete.functor D) (F ⋙ G) := comp_preservesColimit F G
  let e : F ⋙ G ≅ E := NatIso.ofComponents
    (fun M => affineModuleSectionsIso U.property M)
    (fun f => affineModuleSectionsIso_naturality U.property f)
  letI : PreservesColimit (Discrete.functor D) E := preservesColimit_of_natIso _ e
  infer_instance

/-- Affine sections of a quasi-coherent coproduct are the direct sum of the unchanged component sections. -/
def coproductAffineSectionsEquiv (U : X.affineOpens) {J : Type u} [DecidableEq J]
    (D : J → X.Modules) (hD : ∀ j, IsQuasiCoherentModule (D j)) :
    (∐ D).val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (⨁ j, (D j).val.obj (op U.1)) := by
  let E : X.Modules ⥤ ModuleCat Γ(X, U.1) := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : IsIso (sigmaComparison E D) := isIso_sigmaComparison_affineSections U D hD
  exact ((asIso (sigmaComparison E D)).symm ≪≫
    ModuleCat.coprodIsoDirectSum (fun j => E.obj (D j))).toLinearEquiv

/-- The affine coproduct comparison sends every actual sheaf summand to its direct-sum summand. -/
theorem coproductAffineSectionsEquiv_ι (U : X.affineOpens) {J : Type u} [DecidableEq J]
    (D : J → X.Modules) (hD : ∀ j, IsQuasiCoherentModule (D j)) (j : J)
    (x : (D j).val.obj (op U.1)) :
    coproductAffineSectionsEquiv U D hD ((Sigma.ι D j).val.app (op U.1) x) =
      DirectSum.lof Γ(X, U.1) J (fun j => (D j).val.obj (op U.1)) j x := by
  let E : X.Modules ⥤ ModuleCat Γ(X, U.1) := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : IsIso (sigmaComparison E D) := isIso_sigmaComparison_affineSections U D hD
  exact congrArg (fun f : E.obj (D j) ⟶ _ => f x)
    (by
      change E.map (Sigma.ι D j) ≫ inv (sigmaComparison E D) ≫
        (ModuleCat.coprodIsoDirectSum (fun j => E.obj (D j))).hom = _
      rw [map_ι_comp_inv_sigmaComparison_assoc, ModuleCat.ι_coprodIsoDirectSum_hom])

/-- The inverse affine comparison returns the original sheaf coproduct summand. -/
theorem coproductAffineSectionsEquiv_symm_lof (U : X.affineOpens) {J : Type u} [DecidableEq J]
    (D : J → X.Modules) (hD : ∀ j, IsQuasiCoherentModule (D j)) (j : J)
    (x : (D j).val.obj (op U.1)) :
    (coproductAffineSectionsEquiv U D hD).symm
        (DirectSum.lof Γ(X, U.1) J (fun j => (D j).val.obj (op U.1)) j x) =
      (Sigma.ι D j).val.app (op U.1) x := by
  apply (coproductAffineSectionsEquiv U D hD).injective
  rw [LinearEquiv.apply_symm_apply, coproductAffineSectionsEquiv_ι]

/-- The affine comparison identifies actual coproduct-induced sheaf maps with the existing direct-sum map. -/
theorem coproductAffineSectionsEquiv_desc (U : X.affineOpens) {J : Type u} [DecidableEq J]
    (D : J → X.Modules) (hD : ∀ j, IsQuasiCoherentModule (D j)) {N : X.Modules}
    (f : ∀ j, D j ⟶ N) :
    ((Sigma.desc f).val.app (op U.1)).hom.comp
        (coproductAffineSectionsEquiv U D hD).symm.toLinearMap =
      DirectSum.toModule Γ(X, U.1) J (N.val.obj (op U.1))
        (fun j => (f j).val.app (op U.1) |>.hom) := by
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro x
  change (Sigma.desc f).val.app (op U.1)
      ((coproductAffineSectionsEquiv U D hD).symm
        (DirectSum.lof Γ(X, U.1) J (fun j => (D j).val.obj (op U.1)) j x)) = _
  rw [coproductAffineSectionsEquiv_symm_lof]
  simpa only [LinearMap.comp_apply, DirectSum.toModule_lof] using
    congrArg (fun g : D j ⟶ N => g.val.app (op U.1) x) (Sigma.ι_desc f j)

/-- An epimorphism of quasi-coherent sheaves is surjective on each actual affine section module.
Quasi-coherence supplies both affine tilde presentations, rather than assuming section exactness. -/
theorem affineSections_surjective_of_epi {M N : X.Modules} (f : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) [Epi f]
    (U : X.affineOpens) : Function.Surjective ((f.val.app (op U.1)).hom) :=
  SchemeDescent.affineSections_surjective_of_epi f hM hN U

/-- Actual quasi-coherent sheaf surjectivity is exactly surjectivity of its affine coefficient maps. -/
theorem epi_iff_affineSections_surjective {M N : X.Modules} (f : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) :
    Epi f ↔ ∀ U : X.affineOpens, Function.Surjective ((f.val.app (op U.1)).hom) :=
  ⟨fun h => by letI := h; exact affineSections_surjective_of_epi f hM hN,
    epi_of_affineSections_surjective f⟩

variable {S : Type u} {Op : S → S → Type u} {p q : S → ℕ}

/-- Finite products of the specified free sheaves are the actual free sheaf on all their coordinates. -/
def finiteProductFreeIso {J : Type u} [Finite J] (r : J → ℕ) :
    (∏ᶜ fun j => freeModule X (r j)) ≅
      SheafOfModules.free (R := X.ringCatSheaf) (Σ j, ULift.{u} (Fin (r j))) :=
  (biproduct.isoProduct (fun j => freeModule X (r j))).symm ≪≫
    biproduct.isoCoproduct (fun j => freeModule X (r j)) ≪≫
      sigmaSigmaIso (fun j => ULift.{u} (Fin (r j)))
        (fun _ _ => SheafOfModules.unit X.ringCatSheaf)

/-- Arbitrary free sheaves commute with actual scheme pullback. -/
private def freeSheafPullbackIso {Y : Scheme.{u}} (f : Y ⟶ X) (J : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free (R := X.ringCatSheaf) J) ≅
      SheafOfModules.free (R := Y.ringCatSheaf) J := by
  let F := TopologicalSpace.Opens.map f.base
  let G := Functor.fromPUnit.{0} (⊤ : X.Opens)
  letI : G.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  let e : G ⋙ F ≅ Functor.fromPUnit.{0} (⊤ : Y.Opens) :=
    NatIso.ofComponents (fun _ => eqToIso (by rfl))
  letI : (G ⋙ F).Final := (Functor.final_natIso_iff e).mpr inferInstance
  letI : F.Final := Functor.final_of_final_comp G F
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J

/-- Every actual free sheaf has affine tilde presentations on its unchanged coordinate type. -/
theorem freeSheaf_quasiCoherent (J : Type u) :
    IsQuasiCoherentModule (SheafOfModules.free (R := X.ringCatSheaf) J) := by
  intro U
  exact ⟨ModuleCat.of Γ(X, U.1) (J →₀ Γ(X, U.1)),
    ⟨tildeFinsupp J ≪≫ (freeSheafPullbackIso U.property.fromSpec J).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app
        (SheafOfModules.free (R := X.ringCatSheaf) J)).symm⟩⟩

/-- On an affine open, sections of a free sheaf on arbitrary coordinates are its actual free coefficient module. -/
def affineFreeSheafSectionsEquiv (U : X.affineOpens) (J : Type u) :
    (SheafOfModules.free (R := X.ringCatSheaf) J).val.obj (op U.1) ≃ₗ[Γ(X, U.1)]
      (J →₀ Γ(X, U.1)) := by
  let e := tildeFinsupp (R := Γ(X, U.1)) J ≪≫
    (freeSheafPullbackIso U.property.fromSpec J).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app
        (SheafOfModules.free (R := X.ringCatSheaf) J)).symm
  exact (affinePresentationSectionsIso U.property
    (SheafOfModules.free (R := X.ringCatSheaf) J)
    (ModuleCat.of Γ(X, U.1) (J →₀ Γ(X, U.1))) e).symm.toLinearEquiv

/-- The all-word input coproduct is the actual free sheaf on all input-word coordinates. -/
def allInputFreeIso (s : S) :
    allInputModule X Op p s ≅
      SheafOfModules.free (R := X.ringCatSheaf) (Σ w : InputWord Op s, ULift.{u} (Fin (p w.1))) :=
  sigmaSigmaIso (fun w : InputWord Op s => ULift.{u} (Fin (p w.1)))
    (fun _ _ => SheafOfModules.unit X.ringCatSheaf)

/-- All-word input sections retain the original unrestricted word coordinate type on each affine chart. -/
def allInputSectionsEquiv (U : X.affineOpens) (s : S) :
    (allInputModule X Op p s).val.obj (op U.1) ≃ₗ[Γ(X, U.1)]
      ((Σ w : InputWord Op s, ULift.{u} (Fin (p w.1))) →₀ Γ(X, U.1)) :=
  by
  let e : (allInputModule X Op p s).val.obj (op U.1) ≃ₗ[Γ(X, U.1)]
      (SheafOfModules.free (R := X.ringCatSheaf)
        (Σ w : InputWord Op s, ULift.{u} (Fin (p w.1)))).val.obj (op U.1) :=
    ((SheafOfModules.evaluation X.ringCatSheaf (op U.1)).mapIso
      (allInputFreeIso (X := X) (Op := Op) (p := p) s)).toLinearEquiv
  exact e.trans (affineFreeSheafSectionsEquiv U _)

/-- The actual all-word input source is quasi-coherent even though its word type can be infinite. -/
theorem allInputModule_quasiCoherent (s : S) : IsQuasiCoherentModule (allInputModule X Op p s) := by
  intro U
  obtain ⟨N, ⟨e⟩⟩ := freeSheaf_quasiCoherent (X := X)
    (Σ w : InputWord Op s, ULift.{u} (Fin (p w.1))) U
  exact ⟨N, ⟨e ≪≫ (Scheme.Modules.restrictFunctor U.property.fromSpec).mapIso
    (allInputFreeIso (X := X) (Op := Op) (p := p) s).symm⟩⟩

/-- Every free sheaf on a finite coordinate type has affine finite-projective presentations. -/
theorem finiteFreeSheaf_isFiniteLocallyFree (J : Type u) [Finite J] :
    IsFiniteLocallyFreeModule (SheafOfModules.free (R := X.ringCatSheaf) J) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  let R := Γ(X, U.1)
  let N := ModuleCat.of R (J →₀ R)
  refine ⟨N, CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨inferInstance, inferInstance⟩, ⟨?_⟩⟩
  exact tildeFinsupp J ≪≫ (freeSheafPullbackIso U.property.fromSpec J).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app
      (SheafOfModules.free (R := X.ringCatSheaf) J)).symm

/-- The bounded observation target is finite locally free with its actual finite word coordinates. -/
theorem boundedOutputModule_isFiniteLocallyFree [Finite S] [∀ s t, Finite (Op s t)]
    (s : S) (d : ℕ) : IsFiniteLocallyFreeModule (boundedOutputModule X Op q s d) := by
  let e := finiteProductFreeIso (X := X) (fun w : ShortOutputWord Op s d => q w.1.1)
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp
    (finiteFreeSheaf_isFiniteLocallyFree (X := X) (Σ w : ShortOutputWord Op s d,
      ULift.{u} (Fin (q w.1.1)))) U
  exact ⟨N, hN, ⟨eN ≪≫ (Scheme.Modules.restrictFunctor U.property.fromSpec).mapIso e.symm⟩⟩

/-- The actual section maps form the coefficient system used in affine finite-word reduction. -/
def affineSectionsSystem (A : LinearSystem X Op p q) (U : X.Opens) :
    MinimalRing.LinearSystem (R := Γ(X, U)) Op
      (fun s => (A.carrier s).val.obj (op U)) (fun s => Fin (p s) → Γ(X, U)) where
  input s := ((A.input s).val.app (op U)).hom.comp (freeModuleSectionsEquivOnOpen X U (p s)).symm.toLinearMap
  operation e := ((A.operation e).val.app (op U)).hom

/-- The affine coefficient observation uses the prescribed output coordinates. -/
def affineSectionsObservation (A : LinearSystem X Op p q) (U : X.Opens) (s : S) :
    (A.carrier s).val.obj (op U) →ₗ[Γ(X, U)] (Fin (q s) → Γ(X, U)) :=
  (freeModuleSectionsEquivOnOpen X U (q s)).toLinearMap.comp ((A.observe s).val.app (op U)).hom

/-- The actual bounded output product has the same named-word coordinate modules as the ring theorem. -/
def boundedOutputSectionsEquiv (U : X.Opens) (s : S) (d : ℕ) :
    (boundedOutputModule X Op q s d).val.obj (op U) ≃ₗ[Γ(X, U)]
      (∀ w : ShortOutputWord Op s d, Fin (q w.1.1) → Γ(X, U)) :=
  (productSectionsEquiv U (fun w : ShortOutputWord Op s d => freeModule X (q w.1.1))).trans
    (LinearEquiv.piCongrRight fun w => freeModuleSectionsEquivOnOpen X U (q w.1.1))

/-- Actual word evaluation commutes with taking section coefficient maps. -/
theorem evaluate_affineSectionsSystem (A : LinearSystem X Op p q) (U : X.Opens)
    {s t : S} (w : Word Op s t) :
    MinimalRing.evaluate (affineSectionsSystem A U) w = ((evaluate A w).val.app (op U)).hom := by
  induction w with
  | nil => rfl
  | snoc w e ih =>
    rw [MinimalRing.evaluate_snoc, ih]
    rfl
/-- The actual finite observation map becomes the existing ring finite observation map on sections. -/
theorem boundedObservationMap_affineSections (A : LinearSystem X Op p q) (U : X.Opens)
    (s : S) (d : ℕ) :
    (boundedOutputSectionsEquiv (Op := Op) (q := q) U s d).toLinearMap.comp
        ((boundedObservationMap A s d).val.app (op U)).hom =
      MinimalRing.boundedObservationMap (affineSectionsSystem A U)
        (affineSectionsObservation A U) s d := by
  apply LinearMap.ext
  intro x
  funext w
  change freeModuleSectionsEquivOnOpen X U (q w.1.1)
      ((Pi.π (fun v : ShortOutputWord Op s d => freeModule X (q v.1.1)) w).val.app (op U)
        ((boundedObservationMap A s d).val.app (op U) x)) = _
  simp only [MinimalRing.boundedObservationMap, LinearMap.pi_apply,
    LinearMap.comp_apply, affineSectionsObservation, evaluate_affineSectionsSystem]
  have h := boundedObservationMap_π A s d w
  exact congrArg (fun f => freeModuleSectionsEquivOnOpen X U (q w.1.1)
    (f.val.app (op U) x)) h


end

end SHIGURE.MinimalScheme
