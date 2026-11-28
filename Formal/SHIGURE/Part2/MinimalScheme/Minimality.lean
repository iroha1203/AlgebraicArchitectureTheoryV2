import Formal.SHIGURE.Part2.MinimalScheme.PullbackEpiLocus
import Formal.SHIGURE.Part2.MinimalScheme.EpiLocus
import Formal.SHIGURE.Part2.MinimalRing.DualBaseChangeEquiv
import Formal.SHIGURE.Part2.MinimalRing.ObservationSplit
import Formal.SHIGURE.Part2.MinimalScheme.AffineComparison
import Formal.SHIGURE.Part2.MinimalScheme.WordMaps
import Formal.SHIGURE.Part2.MinimalRing.MinimalityCriterion
import Formal.SHIGURE.Part2.Schemes.ConstantRank
import Formal.SHIGURE.Part2.Schemes.ModuleTensor
import Formal.SHIGURE.Part2.Schemes.ModuleHom
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback
import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSections
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Core
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Minimal sheaf systems and the finite-word criterion

Setting 23.7 and Lemma 23.8: minimality means surjectivity of actual
all-word reachability and of the coproduct of the individual dual
observations. The finite-word criterion, arbitrary pullback, local
observation splitting, and the open locus are stated for the actual
module-sheaf maps.

## Implementation notes

The sheaf Hom is specified both by its sections on every open and by
the tensor-Hom universal property. Its dual is Hom into the structure
module. The source of all-word dual observation is a coproduct of the
duals of the individual finite free output sheaves. It is not the dual
of the infinite observation product.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules SHIGURE.Minimal SHIGURE.SchemeDescent
open scoped BigOperators DirectSum TensorProduct

noncomputable section

universe u

variable {X Y : Scheme.{u}}

/-- The actual sheaf of local module-sheaf morphisms, constructed from compatible local maps. -/
def homModule (M N : X.Modules) : X.Modules := moduleHom M N

/-- Local sections of the sheaf Hom are actual morphisms on the restricted open subscheme. -/
def homModuleSectionsEquiv (M N : X.Modules) (U : X.Opens) :
    Γ(homModule M N, U) ≃ (M.restrict U.ι ⟶ N.restrict U.ι) :=
  moduleHomSectionsEquiv M N U

/-- The sheaf Hom has the actual sheaf tensor-Hom universal property. -/
def homModuleHomEquiv (M N P : X.Modules) :
    (tensorModule P M ⟶ N) ≃ (P ⟶ homModule M N) :=
  moduleHomHomEquiv M N P

/-- Tensor-Hom representation is natural for every actual morphism in the test-module variable. -/
theorem homModuleHomEquiv_precomp (M N P Q : X.Modules) (f : Q ⟶ P)
    (g : tensorModule P M ⟶ N) :
    homModuleHomEquiv M N Q (tensorModuleMap f (𝟙 M) ≫ g) =
      f ≫ homModuleHomEquiv M N P g := by
  exact moduleHomHomEquiv_precomp M N P Q f g

/-- The dual sheaf is the actual sheaf Hom into the structure module. -/
def dualModule (M : X.Modules) : X.Modules := homModule M (unitModule X)

/-- Precomposition with an actual sheaf map induces the contravariant dual map. -/
def dualMap {M N : X.Modules} (f : M ⟶ N) : dualModule N ⟶ dualModule M :=
  homModuleHomEquiv M (unitModule X) (dualModule N)
    (tensorModuleMap (𝟙 (dualModule N)) f ≫
      (homModuleHomEquiv N (unitModule X) (dualModule N)).symm (𝟙 (dualModule N)))

/-- The evaluation equation for the contravariant map represented by sheaf tensor-Hom. -/
private theorem dualMap_evaluation {M N : X.Modules} (f : M ⟶ N) :
    tensorModuleMap (dualMap f) (𝟙 M) ≫
        (homModuleHomEquiv M (unitModule X) (dualModule M)).symm (𝟙 (dualModule M)) =
      tensorModuleMap (𝟙 (dualModule N)) f ≫
        (homModuleHomEquiv N (unitModule X) (dualModule N)).symm (𝟙 (dualModule N)) := by
  apply (homModuleHomEquiv M (unitModule X) (dualModule N)).injective
  rw [homModuleHomEquiv_precomp, Equiv.apply_symm_apply, Category.comp_id]
  rfl

/-- Tensor-Hom evaluation identifies the dual map with precomposition of local morphisms. -/
private theorem dualMap_eq_moduleHomPrecomp {M N : X.Modules} (f : M ⟶ N) :
    dualMap f = moduleHomPrecomp f (unitModule X) := by
  change moduleHomHomEquiv M (unitModule X) (moduleHom N (unitModule X))
      (tensorModuleMap (𝟙 (moduleHom N (unitModule X))) f ≫
        (moduleHomHomEquiv N (unitModule X) (moduleHom N (unitModule X))).symm
          (𝟙 (moduleHom N (unitModule X)))) = _
  rw [moduleHomHomEquiv_map_left, Equiv.apply_symm_apply, Category.id_comp]

/-- On every open, the actual dual map is precomposition by the restricted sheaf morphism. -/
theorem dualMap_sections {M N : X.Modules} (f : M ⟶ N) (U : X.Opens)
    (a : Γ(dualModule N, U)) :
    homModuleSectionsEquiv M (unitModule X) U ((dualMap f).app U a) =
      (Scheme.Modules.restrictFunctor U.ι).map f ≫
        homModuleSectionsEquiv N (unitModule X) U a := by
  rw [dualMap_eq_moduleHomPrecomp]
  exact moduleHomSectionsEquiv_precomp f (unitModule X) U a

/-- Tensoring with a fixed map is additive in the first argument; this is an API lemma
for the actual sheafified tensor, used by finite dual comparisons. -/
private theorem tensorModuleMap_add_left {M M' N N' : X.Modules}
    (f g : M ⟶ M') (h : N ⟶ N') :
    tensorModuleMap (f + g) h = tensorModuleMap f h + tensorModuleMap g h := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)
  letI : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  letI : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have maps : PresheafOfModules.Monoidal.tensorHom (f + g).val h.val =
      PresheafOfModules.Monoidal.tensorHom f.val h.val +
        PresheafOfModules.Monoidal.tensorHom g.val h.val := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change ((f.val.app U).hom m + (g.val.app U).hom m) ⊗ₜ[X.presheaf.obj U]
      (h.val.app U).hom n =
      (f.val.app U).hom m ⊗ₜ[X.presheaf.obj U] (h.val.app U).hom n +
        (g.val.app U).hom m ⊗ₜ[X.presheaf.obj U] (h.val.app U).hom n
    exact TensorProduct.add_tmul _ _ _
  change F.map (PresheafOfModules.Monoidal.tensorHom (f + g).val h.val) =
    F.map (PresheafOfModules.Monoidal.tensorHom f.val h.val) +
      F.map (PresheafOfModules.Monoidal.tensorHom g.val h.val)
  rw [maps, Functor.map_add]

/-- Tensoring with a fixed map is additive in the second argument. -/
private theorem tensorModuleMap_add_right {M M' N N' : X.Modules}
    (f : M ⟶ M') (g h : N ⟶ N') :
    tensorModuleMap f (g + h) = tensorModuleMap f g + tensorModuleMap f h := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)
  letI : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  letI : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have maps : PresheafOfModules.Monoidal.tensorHom f.val (g + h).val =
      PresheafOfModules.Monoidal.tensorHom f.val g.val +
        PresheafOfModules.Monoidal.tensorHom f.val h.val := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change (f.val.app U).hom m ⊗ₜ[X.presheaf.obj U]
      ((g.val.app U).hom n + (h.val.app U).hom n) =
      (f.val.app U).hom m ⊗ₜ[X.presheaf.obj U] (g.val.app U).hom n +
        (f.val.app U).hom m ⊗ₜ[X.presheaf.obj U] (h.val.app U).hom n
    exact TensorProduct.tmul_add _ _ _
  change F.map (PresheafOfModules.Monoidal.tensorHom f.val (g + h).val) =
    F.map (PresheafOfModules.Monoidal.tensorHom f.val g.val) +
      F.map (PresheafOfModules.Monoidal.tensorHom f.val h.val)
  rw [maps, Functor.map_add]

/-- Evaluation realizes the inverse tensor-Hom bijection on actual morphisms. -/
private theorem homModuleHomEquiv_symm_apply (M N P : X.Modules)
    (f : P ⟶ homModule M N) :
    (homModuleHomEquiv M N P).symm f = tensorModuleMap f (𝟙 M) ≫
      (homModuleHomEquiv M N (homModule M N)).symm (𝟙 (homModule M N)) := by
  apply (homModuleHomEquiv M N P).injective
  rw [Equiv.apply_symm_apply, homModuleHomEquiv_precomp,
    Equiv.apply_symm_apply, Category.comp_id]

/-- The actual contravariant dual map preserves addition. -/
theorem dualMap_add {M N : X.Modules} (f g : M ⟶ N) :
    dualMap (f + g) = dualMap f + dualMap g := by
  have hfg := dualMap_evaluation (f + g)
  have hf := dualMap_evaluation f
  have hg := dualMap_evaluation g
  dsimp only [dualModule] at hfg hf hg
  apply (homModuleHomEquiv M (unitModule X) (dualModule N)).symm.injective
  rw [homModuleHomEquiv_symm_apply M (unitModule X) (dualModule N) (dualMap (f + g)),
    homModuleHomEquiv_symm_apply M (unitModule X) (dualModule N) (dualMap f + dualMap g),
    tensorModuleMap_add_left, Preadditive.add_comp, hfg, hf, hg,
    tensorModuleMap_add_right, Preadditive.add_comp]

/-- The actual sheaf dual preserves identity maps. -/
@[simp] theorem dualMap_id (M : X.Modules) : dualMap (𝟙 M) = 𝟙 (dualModule M) := by
  simp only [dualMap, tensorModuleMap_id, Category.id_comp, Equiv.apply_symm_apply]

/-- The actual sheaf dual reverses composition. -/
theorem dualMap_comp {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  have interchange : tensorModuleMap (dualMap g) (𝟙 M) ≫
      tensorModuleMap (𝟙 (dualModule N)) f =
      tensorModuleMap (𝟙 (dualModule P)) f ≫ tensorModuleMap (dualMap g) (𝟙 N) := by
    rw [← tensorModuleMap_comp, ← tensorModuleMap_comp]
    simp only [Category.comp_id, Category.id_comp]
  change homModuleHomEquiv M (unitModule X) (dualModule P)
      (tensorModuleMap (𝟙 (dualModule P)) (f ≫ g) ≫ _) =
    dualMap g ≫ homModuleHomEquiv M (unitModule X) (dualModule N)
      (tensorModuleMap (𝟙 (dualModule N)) f ≫ _)
  rw [← homModuleHomEquiv_precomp]
  congr 1
  rw [← Category.assoc, interchange, Category.assoc, dualMap_evaluation]
  rw [← Category.assoc, ← tensorModuleMap_comp]
  simp only [Category.id_comp]

/-- The additive dual sends the zero sheaf morphism to zero. -/
theorem dualMap_zero (M N : X.Modules) : dualMap (0 : M ⟶ N) = 0 := by
  have h := dualMap_add (0 : M ⟶ N) 0
  rw [add_zero] at h
  have e : dualMap (0 : M ⟶ N) + 0 = dualMap (0 : M ⟶ N) + dualMap (0 : M ⟶ N) := by
    simpa only [add_zero] using h
  exact (add_left_cancel e).symm

/-- Finite sums of actual maps are preserved by the additive dual. -/
private theorem dualMap_sum {M N : X.Modules} {J : Type*}
    (t : Finset J) (f : J → (M ⟶ N)) : dualMap (∑ j ∈ t, f j) = ∑ j ∈ t, dualMap (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, dualMap_zero]
  | @insert j t h ih => simp only [Finset.sum_insert h, dualMap_add, ih]

/-- Isomorphisms of sheaves induce contravariant dual isomorphisms. -/
private def dualModuleIso {M N : X.Modules} (e : M ≅ N) : dualModule N ≅ dualModule M where
  hom := dualMap e.hom
  inv := dualMap e.inv
  hom_inv_id := by rw [← dualMap_comp, e.inv_hom_id, dualMap_id]
  inv_hom_id := by rw [← dualMap_comp, e.hom_inv_id, dualMap_id]

/-- A finite product of module sheaves supplies its canonical biproduct. -/
private noncomputable instance moduleHasBiproduct {J : Type u} [Finite J] (F : J → X.Modules) :
    HasBiproduct F := HasBiproduct.of_hasProduct F

/-- Duality exchanges a finite biproduct with the coproduct of the component duals. -/
private def dualBiproductIso {J : Type u} [Fintype J] (F : J → X.Modules) :
    ∐ (fun j => dualModule (F j)) ≅ dualModule (⨁ F) where
  hom := Sigma.desc (fun j => dualMap (biproduct.π F j))
  inv := ∑ j, dualMap (biproduct.ι F j) ≫ Sigma.ι (fun j => dualModule (F j)) j
  hom_inv_id := by
    classical
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_desc, Preadditive.comp_sum, ← Category.assoc, ← dualMap_comp]
    rw [Finset.sum_eq_single i]
    · rw [biproduct.ι_π_self, dualMap_id, Category.id_comp, Category.comp_id]
    · intro j _ hj
      rw [biproduct.ι_π_ne _ hj, dualMap_zero, Limits.zero_comp]
    · simp
  inv_hom_id := by
    classical
    rw [Preadditive.sum_comp]
    simp only [Category.assoc, Sigma.ι_desc, ← dualMap_comp]
    rw [← dualMap_sum, Limits.IsBilimit.total (biproduct.isBilimit F), dualMap_id]

/-- The finite-product version of the canonical componentwise dual comparison. -/
private def dualFiniteProductIso {J : Type u} [Finite J] (F : J → X.Modules) :
    ∐ (fun j => dualModule (F j)) ≅ dualModule (∏ᶜ F) := by
  letI := Fintype.ofFinite J
  exact dualBiproductIso F ≪≫ (dualModuleIso (biproduct.isoProduct F)).symm

/-- Every component of the finite dual comparison is the actual dual projection. -/
private theorem ι_dualFiniteProductIso {J : Type u} [Finite J] (F : J → X.Modules) (j : J) :
    Sigma.ι (fun j => dualModule (F j)) j ≫ (dualFiniteProductIso F).hom =
      dualMap (Pi.π F j) := by
  letI := Fintype.ofFinite J
  change Sigma.ι (fun j => dualModule (F j)) j ≫
    (Sigma.desc (fun j => dualMap (biproduct.π F j)) ≫
      dualMap (biproduct.isoProduct F).inv) = _
  rw [Sigma.ι_desc_assoc, ← dualMap_comp, biproduct.isoProduct_inv, biproduct.lift_π]

/-- Coordinate pullback used before the public system-pullback construction. -/
private def freeModulePullbackIsoForDual (f : Y ⟶ X) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (freeModule X n) ≅ freeModule Y n := by
  let F := Opens.map f.base
  let G := Functor.fromPUnit.{0} (⊤ : X.Opens)
  letI : G.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  let e : G ⋙ F ≅ Functor.fromPUnit.{0} (⊤ : Y.Opens) :=
    NatIso.ofComponents (fun _ => eqToIso (by rfl))
  letI : (G ⋙ F).Final := (Functor.final_natIso_iff e).mpr inferInstance
  letI : F.Final := Functor.final_of_final_comp G F
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n))

/-- The actual tensor sheaf inherits its right unit from presheaf tensor and sheafification. -/
private def tensorUnitRightIso (M : X.Modules) : tensorModule M (unitModule X) ≅ M := by
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (MonoidalCategory.rightUnitor M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).counit).app M

/-- Right-unit naturality supplies the representing comparison for the structure-module dual. -/
private theorem tensorUnitRightIso_naturality {M N : X.Modules} (f : M ⟶ N) :
    tensorModuleMap f (𝟙 (unitModule X)) ≫ (tensorUnitRightIso N).hom =
      (tensorUnitRightIso M).hom ≫ f := by
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)
  change F.map (PresheafOfModules.Monoidal.tensorHom f.val (𝟙 _)) ≫
      (F.map (MonoidalCategory.rightUnitor N.val).hom ≫ _) =
    (F.map (MonoidalCategory.rightUnitor M.val).hom ≫ _) ≫ f
  have h : PresheafOfModules.Monoidal.tensorHom f.val (𝟙 _) ≫
      (MonoidalCategory.rightUnitor N.val).hom =
      (MonoidalCategory.rightUnitor M.val).hom ≫ f.val :=
    MonoidalCategory.rightUnitor_naturality f.val
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc]
  exact congrArg (F.map (MonoidalCategory.rightUnitor M.val).hom ≫ ·)
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).counit.naturality f)

/-- Tensor-Hom and the right unit identify the actual dual of the structure module. -/
private def unitModuleDualIso (X : Scheme.{u}) : dualModule (unitModule X) ≅ unitModule X := by
  let e : yoneda.obj (dualModule (unitModule X)) ≅ yoneda.obj (unitModule X) :=
    NatIso.ofComponents (fun P => Equiv.toIso
      ((homModuleHomEquiv (unitModule X) (unitModule X) P.unop).symm.trans
        (Iso.homCongr (tensorUnitRightIso P.unop) (Iso.refl (unitModule X)))))
      (by
        intro P Q f
        funext g
        change (tensorUnitRightIso Q.unop).inv ≫
            (homModuleHomEquiv (unitModule X) (unitModule X) Q.unop).symm (f.unop ≫ g) ≫ 𝟙 _ =
          f.unop ≫ ((tensorUnitRightIso P.unop).inv ≫
            (homModuleHomEquiv (unitModule X) (unitModule X) P.unop).symm g ≫ 𝟙 _)
        rw [Category.comp_id, Category.comp_id]
        have h : (homModuleHomEquiv (unitModule X) (unitModule X) Q.unop).symm (f.unop ≫ g) =
            tensorModuleMap f.unop (𝟙 (unitModule X)) ≫
              (homModuleHomEquiv (unitModule X) (unitModule X) P.unop).symm g := by
          apply (homModuleHomEquiv (unitModule X) (unitModule X) Q.unop).injective
          rw [Equiv.apply_symm_apply, homModuleHomEquiv_precomp, Equiv.apply_symm_apply]
        rw [h, ← Category.assoc, ← Category.assoc]
        congr 1
        apply (cancel_mono (tensorUnitRightIso P.unop).hom).1
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [tensorUnitRightIso_naturality, Iso.inv_hom_id_assoc])
  exact Yoneda.fullyFaithful.preimageIso e

/-- The prescribed coordinate sheaf is finite locally free on every scheme. -/
theorem freeModule_isFiniteLocallyFree (X : Scheme.{u}) (n : ℕ) :
    IsFiniteLocallyFreeModule (freeModule X n) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  let R := Γ(X, U.1)
  let N := ModuleCat.of R (ULift.{u} (Fin n) →₀ R)
  refine ⟨N, SHIGURE.CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨inferInstance, inferInstance⟩, ⟨?_⟩⟩
  exact tildeFinsupp (ULift.{u} (Fin n)) ≪≫
    (freeModulePullbackIsoForDual U.property.fromSpec n).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app
      (freeModule X n)).symm

/-- Finite local freeness of a carrier supplies finite projective actual sections
on every affine open through its scalar-preserving tilde presentation. -/
private theorem affineSections_finiteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) :
    SHIGURE.CoefficientDescent.FiniteLocallyFree Γ(X, U.1) (M.val.obj (Opposite.op U.1)) := by
  obtain ⟨N, hn, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM U
  let a := affinePresentationSectionsIso U.property M N e
  letI := hn.finitePresentation
  letI := hn.projective
  exact SHIGURE.CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨Module.Finite.equiv a.toLinearEquiv, Module.Projective.of_equiv a.toLinearEquiv⟩

/-- Prescribed carrier rank is the rank of its actual section module on every affine open. -/
private theorem affineSections_hasRank (M : X.Modules) (n : ℕ)
    (hM : IsFiniteLocallyFreeOfRank M n) (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U.1)) :
    Module.rankAtStalk (M.val.obj (Opposite.op U.1)) p = n := by
  obtain ⟨N, _, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM.1 U
  let a := affinePresentationSectionsIso U.property M N e
  exact (congrFun (Module.rankAtStalk_eq_of_equiv a.toLinearEquiv) p).symm.trans
    ((hM.2 U).rank N e p)

/-- Restriction along a scheme isomorphism gives an equivalence of the actual module categories. -/
private def restrictModuleEquivalence (e : X ≅ Y) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (restrictFunctor e.inv) (restrictFunctor e.hom)
    ((restrictFunctorId (X := X)).symm ≪≫
      (restrictFunctorCongr e.hom_inv_id.symm) ≪≫ restrictFunctorComp e.hom e.inv)
    ((restrictFunctorComp e.inv e.hom).symm ≪≫
      restrictFunctorCongr e.inv_hom_id ≪≫ restrictFunctorId)

/-- The tilde adjunction detects maps out of a quasi-coherent affine module through global sections. -/
private def affineGlobalHomEquiv (R : CommRingCat.{u}) (M N : (Spec R).Modules)
    (hM : (tilde.functor R).essImage M) :
    (M ⟶ N) ≃ (moduleSpecΓFunctor.obj M ⟶ moduleSpecΓFunctor.obj N) := by
  letI : IsIso M.fromTildeΓ := isIso_fromTildeΓ_iff.mpr hM
  let e := (Iso.homCongr (asIso M.fromTildeΓ).symm (Iso.refl N)).trans
    ((tilde.adjunction (R := R)).homEquiv (moduleSpecΓFunctor.obj M) N)
  exact e

/-- The affine Hom comparison is the actual map on global sections. -/
private theorem affineGlobalHomEquiv_apply (R : CommRingCat.{u}) (M N : (Spec R).Modules)
    (hM : (tilde.functor R).essImage M) (f : M ⟶ N) :
    affineGlobalHomEquiv R M N hM f = moduleSpecΓFunctor.map f := by
  change (tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M) ≫
    moduleSpecΓFunctor.map (M.fromTildeΓ ≫ f ≫ 𝟙 N) = moduleSpecΓFunctor.map f
  rw [Category.comp_id, Functor.map_comp, ← Category.assoc]
  have h : (tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M) ≫
      moduleSpecΓFunctor.map M.fromTildeΓ = 𝟙 _ :=
    (tilde.adjunction (R := R)).right_triangle_components M
  rw [h, Category.id_comp]

/-- Local morphisms on an affine open can be read on its spectrum chart. -/
private def affineRestrictionHomEquiv (M N : X.Modules) (U : X.affineOpens) :
    (M.restrict U.1.ι ⟶ N.restrict U.1.ι) ≃
      (M.restrict U.property.fromSpec ⟶ N.restrict U.property.fromSpec) := by
  let e := restrictModuleEquivalence U.property.isoSpec
  exact e.fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr ((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app M).symm
      ((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app N).symm)

/-- For a quasi-coherent source, affine local maps are exactly the maps of actual section modules. -/
private def affineLocalHomSectionsEquiv (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (U : X.affineOpens) :
    (M.restrict U.1.ι ⟶ N.restrict U.1.ι) ≃
      ((M.val.obj (Opposite.op U.1)) →ₗ[Γ(X, U.1)] (N.val.obj (Opposite.op U.1))) :=
  (affineRestrictionHomEquiv M N U).trans
    ((affineGlobalHomEquiv Γ(X, U.1) (M.restrict U.property.fromSpec)
      (N.restrict U.property.fromSpec) (hM U)).trans
      ((Iso.homCongr (affineModuleSectionsIso U.property M)
        (affineModuleSectionsIso U.property N)).trans ModuleCat.homEquiv))

/-- Moving a local morphism to its spectrum chart preserves actual composition. -/
private theorem affineRestrictionHomEquiv_comp (M N P : X.Modules) (U : X.affineOpens)
    (f : M.restrict U.1.ι ⟶ N.restrict U.1.ι)
    (g : N.restrict U.1.ι ⟶ P.restrict U.1.ι) :
    affineRestrictionHomEquiv M P U (f ≫ g) =
      affineRestrictionHomEquiv M N U f ≫ affineRestrictionHomEquiv N P U g := by
  let e := restrictModuleEquivalence U.property.isoSpec
  change ((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app M).hom ≫
      e.functor.map (f ≫ g) ≫ ((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app P).inv = _
  simp only [affineRestrictionHomEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    CategoryTheory.Functor.FullyFaithful.homEquiv_apply, CategoryTheory.Functor.map_comp,
    Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The affine local Hom comparison preserves composition of actual local maps. -/
private theorem affineLocalHomSectionsEquiv_comp (M N P : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (U : X.affineOpens)
    (f : M.restrict U.1.ι ⟶ N.restrict U.1.ι)
    (g : N.restrict U.1.ι ⟶ P.restrict U.1.ι) :
    affineLocalHomSectionsEquiv M P hM U (f ≫ g) =
      (affineLocalHomSectionsEquiv N P hN U g).comp (affineLocalHomSectionsEquiv M N hM U f) := by
  simp only [affineLocalHomSectionsEquiv, Equiv.trans_apply, affineGlobalHomEquiv_apply,
    affineRestrictionHomEquiv_comp, CategoryTheory.Functor.map_comp, Iso.homCongr_apply]
  change ((affineModuleSectionsIso U.property M).inv ≫
      moduleSpecΓFunctor.map (affineRestrictionHomEquiv M N U f) ≫
      moduleSpecΓFunctor.map (affineRestrictionHomEquiv N P U g) ≫
      (affineModuleSectionsIso U.property P).hom).hom =
    (((affineModuleSectionsIso U.property M).inv ≫
        moduleSpecΓFunctor.map (affineRestrictionHomEquiv M N U f) ≫
        (affineModuleSectionsIso U.property N).hom) ≫
      ((affineModuleSectionsIso U.property N).inv ≫
        moduleSpecΓFunctor.map (affineRestrictionHomEquiv N P U g) ≫
        (affineModuleSectionsIso U.property P).hom)).hom
  congr 1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The affine local Hom comparison preserves identity maps. -/
private theorem affineLocalHomSectionsEquiv_id (M : X.Modules)
    (hM : IsQuasiCoherentModule M) (U : X.affineOpens) :
    affineLocalHomSectionsEquiv M M hM U (𝟙 _) = LinearMap.id := by
  simp only [affineLocalHomSectionsEquiv, Equiv.trans_apply, affineGlobalHomEquiv_apply,
    affineRestrictionHomEquiv, Iso.homCongr_apply,
    CategoryTheory.Functor.FullyFaithful.homEquiv_apply, CategoryTheory.Functor.map_id,
    Iso.symm_hom, Iso.symm_inv, Category.id_comp, Iso.hom_inv_id,
    Iso.inv_hom_id]
  rfl

/-- The local spectrum-chart comparison sends restrictions of global maps to their restrictions. -/
private theorem affineRestrictionHomEquiv_restrict {M N : X.Modules} (f : M ⟶ N)
    (U : X.affineOpens) :
    affineRestrictionHomEquiv M N U ((restrictFunctor U.1.ι).map f) =
      (restrictFunctor U.property.fromSpec).map f := by
  let e := restrictFunctorComp U.property.isoSpec.inv U.1.ι
  apply (cancel_mono (e.app N).hom).1
  change ((e.app M).hom ≫
      ((restrictFunctor U.1.ι) ⋙ restrictFunctor U.property.isoSpec.inv).map f ≫
        (e.app N).inv) ≫ (e.app N).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (e.hom.naturality f).symm

/-- On global maps the affine local Hom comparison is the actual map of section modules. -/
private theorem affineLocalHomSectionsEquiv_restrict {M N : X.Modules} (f : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (U : X.affineOpens) :
    affineLocalHomSectionsEquiv M N hM U ((restrictFunctor U.1.ι).map f) =
      (f.val.app (Opposite.op U.1)).hom := by
  simp only [affineLocalHomSectionsEquiv, Equiv.trans_apply, affineGlobalHomEquiv_apply,
    affineRestrictionHomEquiv_restrict, Iso.homCongr_apply]
  change ((affineModuleSectionsIso U.property M).inv ≫
      moduleSpecΓFunctor.map ((restrictFunctor U.property.fromSpec).map f) ≫
        (affineModuleSectionsIso U.property N).hom).hom = _
  rw [affineModuleSectionsIso_naturality, Iso.inv_hom_id_assoc]
  rfl

/-- On an affine chart, the Hom bijection evaluates a local section on the original open. -/
private theorem affineLocalHomSectionsEquiv_eval (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (U : X.affineOpens)
    (a : Γ(moduleHom M N, U.1)) (m : Γ(M, U.1)) :
    affineLocalHomSectionsEquiv M N hM U (moduleHomSectionsEquiv M N U.1 a) m =
      moduleHomEval M N U.1 a m := by
  obtain ⟨x, rfl⟩ := (affineModuleSectionsIso U.property M).toLinearEquiv.surjective m
  simp only [affineLocalHomSectionsEquiv, Equiv.trans_apply, affineGlobalHomEquiv_apply]
  change (affineModuleSectionsIso U.property N).hom
      ((affineRestrictionHomEquiv M N U (moduleHomSectionsEquiv M N U.1 a)).val.app
        (Opposite.op ⊤) ((affineModuleSectionsIso U.property M).inv
          ((affineModuleSectionsIso U.property M).hom x))) = _
  have hx : (affineModuleSectionsIso U.property M).inv
      ((affineModuleSectionsIso U.property M).hom x) = x := by
    change ((affineModuleSectionsIso U.property M).hom ≫
      (affineModuleSectionsIso U.property M).inv) x = x
    rw [Iso.hom_inv_id]
    rfl
  rw [hx, affineModuleSectionsIso_hom_apply]
  change _ = moduleHomEval M N U.1 a ((affineModuleSectionsIso U.property M).hom x)
  rw [affineModuleSectionsIso_hom_apply]
  simp only [affineRestrictionHomEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    CategoryTheory.Functor.FullyFaithful.homEquiv_apply, Iso.symm_hom, Iso.symm_inv]
  change N.presheaf.map _
    ((((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app M).hom ≫
      (restrictFunctor U.property.isoSpec.inv).map (moduleHomSectionsEquiv M N U.1 a) ≫
      ((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app N).inv).app ⊤ x) = _
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  have hm := restrictFunctorComp_hom_app_app (U := ⊤) U.property.isoSpec.inv U.1.ι M
  change (((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app M).hom).app ⊤ = _ at hm
  have hn := restrictFunctorComp_inv_app_app (U := ⊤) U.property.isoSpec.inv U.1.ι N
  change (((restrictFunctorComp U.property.isoSpec.inv U.1.ι).app N).inv).app ⊤ = _ at hn
  rw [hm, hn]
  let W := U.property.isoSpec.inv ''ᵁ (⊤ : (Spec Γ(X, U.1)).Opens)
  let V := U.1.ι ''ᵁ W
  let T := U.property.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U.1)).Opens)
  have c : V = T := (Scheme.Hom.comp_image U.property.isoSpec.inv U.1.ι ⊤).symm
  have t : T = U.1 :=
    U.property.fromSpec.image_top_eq_opensRange.trans U.property.opensRange_fromSpec
  let i : V ⟶ U.1 := homOfLE (U.1.ι_image_le W)
  let k : U.1 ⟶ V := eqToHom (t.symm.trans c.symm)
  change N.presheaf.map (eqToHom t.symm).op
      (N.presheaf.map (eqToHom c.symm).op
        ((moduleHomSectionsEquiv M N U.1 a).app W (M.presheaf.map (eqToHom c).op x))) =
    moduleHomEval M N U.1 a (M.presheaf.map (eqToHom t.symm).op x)
  rw [moduleHomSectionsEquiv_app]
  have inner : M.presheaf.map (eqToHom c).op x =
      M.presheaf.map i.op (M.presheaf.map (eqToHom t.symm).op x) := by
    change M.presheaf.map (eqToHom c).op x =
      (M.presheaf.map (eqToHom t.symm).op ≫ M.presheaf.map i.op) x
    rw [← M.presheaf.map_comp]
    exact congrArg (fun j => M.presheaf.map j x) (Subsingleton.elim _ _)
  have outer (z : Γ(N, V)) :
      N.presheaf.map (eqToHom t.symm).op (N.presheaf.map (eqToHom c.symm).op z) =
        N.presheaf.map k.op z := by
    change (N.presheaf.map (eqToHom c.symm).op ≫ N.presheaf.map (eqToHom t.symm).op) z = _
    rw [← N.presheaf.map_comp]
    exact congrArg (fun j => N.presheaf.map j z) (Subsingleton.elim _ _)
  rw [outer, inner]
  have he := moduleHomEval_restrict M N i a (M.presheaf.map (eqToHom t.symm).op x)
  change N.presheaf.map k.op (moduleHomEval M N V
      ((moduleHom M N).presheaf.map i.op a)
      (M.presheaf.map i.op (M.presheaf.map (eqToHom t.symm).op x))) = _
  rw [he]
  change (N.presheaf.map i.op ≫ N.presheaf.map k.op) _ = _
  rw [← N.presheaf.map_comp, show i.op ≫ k.op = 𝟙 _ from Subsingleton.elim _ _,
    N.presheaf.map_id]
  rfl

/-- On every affine open, the actual dual sheaf has the ordinary module dual as its sections. -/
def dualAffineSectionsEquiv (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) :
    (dualModule M).val.obj (Opposite.op U.1) ≃ₗ[Γ(X, U.1)]
      Module.Dual Γ(X, U.1) (M.val.obj (Opposite.op U.1)) := by
  let e := (moduleHomSectionsEquiv M (unitModule X) U.1).trans
    (affineLocalHomSectionsEquiv M (unitModule X) hM.quasiCoherent U)
  have he (a : Γ(moduleHom M (unitModule X), U.1)) :
      e a = moduleHomEval M (unitModule X) U.1 a := by
    ext m
    exact affineLocalHomSectionsEquiv_eval M (unitModule X) hM.quasiCoherent U a m
  exact LinearEquiv.ofBijective (moduleHomEval M (unitModule X) U.1) (by
    have equal : (fun a => moduleHomEval M (unitModule X) U.1 a) = e :=
      funext (fun a => (he a).symm)
    change Function.Bijective (fun a => moduleHomEval M (unitModule X) U.1 a)
    rw [equal]
    exact e.bijective)

/-- The affine dual comparison evaluates the actual local linear morphism on a section. -/
theorem dualAffineSectionsEquiv_apply (M : X.Modules) (hM : IsFiniteLocallyFreeModule M)
    (U : X.affineOpens) (a : Γ(dualModule M, U.1)) (m : Γ(M, U.1)) :
    dualAffineSectionsEquiv M hM U a m = moduleHomEval M (unitModule X) U.1 a m := rfl

/-- The affine dual comparison carries actual sheaf dual maps to the existing module `dualMap`. -/
theorem dualAffineSectionsEquiv_naturality {M N : X.Modules} (f : M ⟶ N)
    (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) (U : X.affineOpens) :
    (dualAffineSectionsEquiv M hM U).toLinearMap.comp
        (((dualMap f).val.app (Opposite.op U.1)).hom) =
      (((f.val.app (Opposite.op U.1)).hom).dualMap).comp
        (dualAffineSectionsEquiv N hN U).toLinearMap := by
  rw [dualMap_eq_moduleHomPrecomp]
  ext a m
  change moduleHomEval M (unitModule X) U.1 ((moduleHomPrecomp f (unitModule X)).app U.1 a) m =
    moduleHomEval N (unitModule X) U.1 a ((f.val.app (Opposite.op U.1)).hom m)
  exact LinearMap.congr_fun (moduleHomEval_precomp f (unitModule X) U.1 a) m

/-- On an affine chart, the actual dual restriction to a principal open is localization. -/
private theorem dualAffineSections_localize (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (r : Γ(X, U.1)) :
    IsLocalizedModule (Submonoid.powers r)
      ((dualModule M).val.map (homOfLE (X.basicOpen_le r)).op).hom := by
  let V : X.affineOpens := ⟨X.basicOpen r, U.property.basicOpen r⟩
  let R := Γ(X, U.1)
  let A := Γ(X, V.1)
  let i := homOfLE (X.basicOpen_le r)
  let a : R ⟶ A := X.presheaf.map i.op
  letI : Algebra R A := a.hom.toAlgebra
  letI : IsLocalization.Away r A := U.property.isLocalization_basicOpen r
  letI : Module R (M.val.obj (Opposite.op V.1)) := Module.compHom _ a.hom
  letI : IsScalarTower R A (M.val.obj (Opposite.op V.1)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  letI : Module R ((dualModule M).val.obj (Opposite.op V.1)) := Module.compHom _ a.hom
  letI : IsScalarTower R A ((dualModule M).val.obj (Opposite.op V.1)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  let p : (M.val.obj (Opposite.op U.1)) →ₗ[R] (M.val.obj (Opposite.op V.1)) :=
    (M.val.map i.op).hom
  let d : ((dualModule M).val.obj (Opposite.op U.1)) →ₗ[R]
      ((dualModule M).val.obj (Opposite.op V.1)) := ((dualModule M).val.map i.op).hom
  letI : IsLocalizedModule (Submonoid.powers r) p :=
    affineSections_localize U.property M (hM.quasiCoherent U) r
  letI : Module.FinitePresentation R (M.val.obj (Opposite.op U.1)) :=
    (affineSections_finiteLocallyFree M hM U).finitePresentation
  let eU := dualAffineSectionsEquiv M hM U
  let eV := (dualAffineSectionsEquiv M hM V).restrictScalars R
  let j := IsLocalizedModule.mapExtendScalars (Submonoid.powers r) p (Algebra.linearMap R A) A
  have equal : j.comp eU.toLinearMap = eV.toLinearMap.comp d := by
    ext b : 1
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers r) p (Algebra.linearMap R A)
    ext m
    change IsLocalizedModule.map (Submonoid.powers r) p (Algebra.linearMap R A)
        (eU b) (p m) = eV (d b) (p m)
    rw [IsLocalizedModule.map_apply]
    change a (moduleHomEval M (unitModule X) U.1 b m) =
      moduleHomEval M (unitModule X) V.1
        ((moduleHom M (unitModule X)).presheaf.map i.op b) (M.presheaf.map i.op m)
    exact (moduleHomEval_restrict M (unitModule X) i b m).symm
  letI : IsLocalizedModule (Submonoid.powers r) j :=
    Module.FinitePresentation.isLocalizedModule_mapExtendScalars
      (Submonoid.powers r) p (Algebra.linearMap R A) A
  have localized : IsLocalizedModule (Submonoid.powers r) (eV.toLinearMap.comp d) := by
    rw [← equal]
    exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers r) j eU
  letI := localized
  have result := IsLocalizedModule.of_linearEquiv (Submonoid.powers r)
    (eV.toLinearMap.comp d) eV.symm
  simpa only [← LinearMap.comp_assoc, LinearEquiv.symm_comp,
    LinearMap.id_comp] using result

/-- A finite locally free source has a quasi-coherent actual dual sheaf. -/
private theorem dualModule_isQuasiCoherent (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) : IsQuasiCoherentModule (dualModule M) := by
  intro U
  apply (hasTildeOn_iff_affineSections_localize U.property (dualModule M)).2
  exact dualAffineSections_localize M hM U

/-- The actual dual of a finite locally free sheaf is again finite locally free. -/
theorem dualModule_isFiniteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) : IsFiniteLocallyFreeModule (dualModule M) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  obtain ⟨N, ⟨e⟩⟩ := dualModule_isQuasiCoherent M hM U
  let a := affinePresentationSectionsIso U.property (dualModule M) N e
  let finite := affineSections_finiteLocallyFree M hM U
  letI := finite.finitePresentation
  letI := finite.projective
  have dualFinite : SHIGURE.CoefficientDescent.FiniteLocallyFree Γ(X, U.1)
      (Module.Dual Γ(X, U.1) (M.val.obj (Opposite.op U.1))) :=
    SHIGURE.CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
      ⟨inferInstance, inferInstance⟩
  have sectionsFinite := finiteLocallyFree_of_moduleIso
    (dualAffineSectionsEquiv M hM U).symm.toModuleIso dualFinite
  exact ⟨N, finiteLocallyFree_of_moduleIso a.symm sectionsFinite, ⟨e⟩⟩

/-- Duality preserves the actual finite locally free carrier rank. -/
theorem dualModule_finiteLocallyFreeOfRank (M : X.Modules) (n : ℕ)
    (hM : IsFiniteLocallyFreeOfRank M n) : IsFiniteLocallyFreeOfRank (dualModule M) n := by
  have hd := dualModule_isFiniteLocallyFree M hM.1
  refine ⟨hd, fun U => ?_⟩
  obtain ⟨N, _, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hd U
  refine ⟨N, ⟨e⟩, fun p => ?_⟩
  let a := affinePresentationSectionsIso U.property (dualModule M) N e
  let finite := affineSections_finiteLocallyFree M hM.1 U
  letI := finite.finitePresentation
  letI := finite.projective
  exact (congrFun (Module.rankAtStalk_eq_of_equiv
      (a.toLinearEquiv.trans (dualAffineSectionsEquiv M hM.1 U))) p).trans
    ((MinimalRing.dual_rankAtStalk_eq (M := M.val.obj (Opposite.op U.1)) p).trans
      (affineSections_hasRank M n hM U p))

/-- The fixed free sheaf is canonically self-dual in its prescribed standard basis. -/
def freeModuleDualIso (X : Scheme.{u}) (n : ℕ) : dualModule (freeModule X n) ≅ freeModule X n := by
  let J := ULift.{u} (Fin n)
  let F : J → X.Modules := fun _ => unitModule X
  exact dualModuleIso (biproduct.isoCoproduct F) ≪≫
    (dualBiproductIso F).symm ≪≫ Sigma.mapIso (fun _ => unitModuleDualIso X)

/-- The canonical dual pullback comparison is the tensor-Hom mate of the
pulled-back evaluation, using the canonical tensor and unit comparisons. -/
private def dualModulePullbackMap (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) :
    (Scheme.Modules.pullback f).obj (dualModule M) ⟶
      dualModule ((Scheme.Modules.pullback f).obj M) :=
  homModuleHomEquiv ((Scheme.Modules.pullback f).obj M) (unitModule Y)
    ((Scheme.Modules.pullback f).obj (dualModule M))
    ((quasiCoherentPullbackTensorIso f (dualModule_isQuasiCoherent M hM)
      hM.quasiCoherent).inv ≫
      (Scheme.Modules.pullback f).map
        ((homModuleHomEquiv M (unitModule X) (dualModule M)).symm (𝟙 _)) ≫
      (RealizationFamilies.unitModulePullbackIso f).hom)

/-- Evaluation fixes the actual forward map of the dual pullback comparison. -/
private theorem dualModulePullbackMap_evaluation (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) :
    tensorModuleMap (dualModulePullbackMap f M hM) (𝟙 ((Scheme.Modules.pullback f).obj M)) ≫
      (homModuleHomEquiv ((Scheme.Modules.pullback f).obj M) (unitModule Y)
        (dualModule ((Scheme.Modules.pullback f).obj M))).symm (𝟙 _) =
    (quasiCoherentPullbackTensorIso f (dualModule_isQuasiCoherent M hM)
      hM.quasiCoherent).inv ≫
      (Scheme.Modules.pullback f).map
        ((homModuleHomEquiv M (unitModule X) (dualModule M)).symm (𝟙 _)) ≫
      (RealizationFamilies.unitModulePullbackIso f).hom := by
  apply (homModuleHomEquiv ((Scheme.Modules.pullback f).obj M) (unitModule Y)
    ((Scheme.Modules.pullback f).obj (dualModule M))).injective
  rw [homModuleHomEquiv_precomp, Equiv.apply_symm_apply, Category.comp_id]
  rfl

/-- The tensor-sheaf evaluation on a pure tensor is evaluation of the local dual map. -/
private theorem tensorDualEvaluation_tmul (M P : X.Modules) (b : P ⟶ dualModule M)
    (U : X.Opensᵒᵖ) (a : P.val.obj U) (m : M.val.obj U) :
    (tensorModuleHomEquiv P M (unitModule X)
      ((homModuleHomEquiv M (unitModule X) P).symm b)).app U
        (a ⊗ₜ[X.presheaf.obj U] m) =
      moduleHomEval M (unitModule X) U.unop (b.val.app U a) m := by
  change ((tensorModuleHomEquiv P M (unitModule X))
    ((tensorModuleHomEquiv P M (unitModule X)).symm
      ((moduleHomPresheafHomEquiv M (unitModule X) P).symm b.val))).app U
        (a ⊗ₜ[X.presheaf.obj U] m) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- On pullback-unit sections the canonical dual map preserves the evaluation pairing. -/
private theorem dualModulePullbackMap_unit_evaluation (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.Opens) (a : Γ(dualModule M, U)) (m : Γ(M, U)) :
    moduleHomEval ((Scheme.Modules.pullback f).obj M) (unitModule Y) (f ⁻¹ᵁ U)
      ((dualModulePullbackMap f M hM).app (f ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule M)).app U a))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U m) =
      f.app U (moduleHomEval M (unitModule X) U a m) := by
  let F := Scheme.Modules.pullback f
  let ev := (homModuleHomEquiv M (unitModule X) (dualModule M)).symm (𝟙 _)
  let q := (homModuleHomEquiv (F.obj M) (unitModule Y) (F.obj (dualModule M))).symm
    (dualModulePullbackMap f M hM)
  have eq : pullbackTensorMap f (dualModule M) M ≫ q =
      F.map ev ≫ (RealizationFamilies.unitModulePullbackIso f).hom := by
    change (quasiCoherentPullbackTensorIso f (dualModule_isQuasiCoherent M hM)
      hM.quasiCoherent).hom ≫ q = _
    dsimp only [q, dualModulePullbackMap]
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  have equal := congrArg (fun k =>
    (tensorModuleHomEquiv (dualModule M) M ((Scheme.Modules.pushforward f).obj (unitModule Y))
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ k)).app (Opposite.op U)
      (a ⊗ₜ[Γ(X, U)] m)) eq
  have left :
      (tensorModuleHomEquiv (dualModule M) M ((Scheme.Modules.pushforward f).obj (unitModule Y))
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (pullbackTensorMap f (dualModule M) M ≫ q))).app (Opposite.op U)
        (a ⊗ₜ[Γ(X, U)] m) =
      (tensorModuleHomEquiv (F.obj (dualModule M)) (F.obj M) (unitModule Y) q).app
        (Opposite.op (f ⁻¹ᵁ U))
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule M)).app U a) ⊗ₜ[_]
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U m)) := by
    rw [Adjunction.homEquiv_naturality_right, tensorModuleHomEquiv_comp]
    change ((Scheme.Modules.pushforward f).map q).val.app (Opposite.op U)
      ((tensorModuleHomEquiv (dualModule M) M _
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (pullbackTensorMap f (dualModule M) M))).app (Opposite.op U)
        (a ⊗ₜ[Γ(X, U)] m)) = _
    rw [pullbackTensorMap_homEquiv_app_tmul]
    rfl
  dsimp only [] at equal
  rw [left] at equal
  change (tensorModuleHomEquiv _ _ _ q).app _ _ = _ at equal
  have pair := tensorDualEvaluation_tmul (X := Y) (F.obj M) (F.obj (dualModule M))
    (dualModulePullbackMap f M hM) (Opposite.op (f ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule M)).app U a)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U m)
  have combined := pair.symm.trans equal
  rw [Adjunction.homEquiv_naturality_left,
    RealizationFamilies.unitModulePullbackIso_homEquiv, tensorModuleHomEquiv_comp] at combined
  change _ = f.app U ((tensorModuleHomEquiv (dualModule M) M (unitModule X) ev).app
    (Opposite.op U) (a ⊗ₜ[Γ(X, U)] m)) at combined
  exact combined.trans (congrArg (f.app U)
    (tensorDualEvaluation_tmul M (dualModule M) (𝟙 _) (Opposite.op U) a m))

/-- The pulled-back evaluation pairing on compatible opens uses the actual section ring map. -/
private theorem dualModulePullbackMap_unit_evaluation_restrict (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.Opens) (V : Y.Opens)
    (inside : V ≤ f ⁻¹ᵁ U) (a : Γ(dualModule M, U)) (m : Γ(M, U)) :
    moduleHomEval ((Scheme.Modules.pullback f).obj M) (unitModule Y) V
      ((dualModulePullbackMap f M hM).app V
        (((Scheme.Modules.pullback f).obj (dualModule M)).presheaf.map (homOfLE inside).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule M)).app U a)))
      (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE inside).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U m)) =
      f.appLE U V inside (moduleHomEval M (unitModule X) U a m) := by
  let F := Scheme.Modules.pullback f
  let i := homOfLE inside
  let b := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule M)).app U a
  have natural := congrArg (fun k => k b) ((dualModulePullbackMap f M hM).val.naturality i.op)
  change (dualModulePullbackMap f M hM).app V ((F.obj (dualModule M)).presheaf.map i.op b) =
    (dualModule (F.obj M)).presheaf.map i.op
      ((dualModulePullbackMap f M hM).app (f ⁻¹ᵁ U) b) at natural
  change moduleHomEval (F.obj M) (unitModule Y) V
    ((dualModulePullbackMap f M hM).app V ((F.obj (dualModule M)).presheaf.map i.op b))
    ((F.obj M).presheaf.map i.op _) = _
  rw [natural]
  exact (moduleHomEval_restrict (F.obj M) (unitModule Y) i
    ((dualModulePullbackMap f M hM).app (f ⁻¹ᵁ U) b)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U m)).trans
      (congrArg (Y.presheaf.map i.op) (dualModulePullbackMap_unit_evaluation f M hM U a m))

/-- The canonical dual comparison is natural before invertibility is established. -/
private theorem dualModulePullbackMap_naturality (f : Y ⟶ X) {M N : X.Modules}
    (g : M ⟶ N) (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) :
    (Scheme.Modules.pullback f).map (dualMap g) ≫ dualModulePullbackMap f M hM =
      dualModulePullbackMap f N hN ≫ dualMap ((Scheme.Modules.pullback f).map g) := by
  let F := Scheme.Modules.pullback f
  let eM := quasiCoherentPullbackTensorIso f (dualModule_isQuasiCoherent M hM) hM.quasiCoherent
  let eN := quasiCoherentPullbackTensorIso f (dualModule_isQuasiCoherent N hN) hN.quasiCoherent
  let e := quasiCoherentPullbackTensorIso f (dualModule_isQuasiCoherent N hN) hM.quasiCoherent
  apply (homModuleHomEquiv (F.obj M) (unitModule Y) (F.obj (dualModule N))).symm.injective
  rw [homModuleHomEquiv_symm_apply (F.obj M) (unitModule Y) (F.obj (dualModule N))
    (F.map (dualMap g) ≫ dualModulePullbackMap f M hM)]
  rw [homModuleHomEquiv_symm_apply (F.obj M) (unitModule Y) (F.obj (dualModule N))
    (dualModulePullbackMap f N hN ≫ dualMap (F.map g))]
  change tensorModuleMap (F.map (dualMap g) ≫ dualModulePullbackMap f M hM) (𝟙 (F.obj M)) ≫
      (homModuleHomEquiv (F.obj M) (unitModule Y) (dualModule (F.obj M))).symm (𝟙 _) =
    tensorModuleMap (dualModulePullbackMap f N hN ≫ dualMap (F.map g)) (𝟙 (F.obj M)) ≫
      (homModuleHomEquiv (F.obj M) (unitModule Y) (dualModule (F.obj M))).symm (𝟙 _)
  rw [show tensorModuleMap (F.map (dualMap g) ≫ dualModulePullbackMap f M hM) (𝟙 (F.obj M)) =
      tensorModuleMap (F.map (dualMap g)) (𝟙 (F.obj M)) ≫
        tensorModuleMap (dualModulePullbackMap f M hM) (𝟙 (F.obj M)) by
        rw [← tensorModuleMap_comp, Category.id_comp], Category.assoc,
      dualModulePullbackMap_evaluation f M hM]
  rw [show tensorModuleMap (dualModulePullbackMap f N hN ≫ dualMap (F.map g)) (𝟙 (F.obj M)) =
      tensorModuleMap (dualModulePullbackMap f N hN) (𝟙 (F.obj M)) ≫
        tensorModuleMap (dualMap (F.map g)) (𝟙 (F.obj M)) by
        rw [← tensorModuleMap_comp, Category.id_comp], Category.assoc, dualMap_evaluation]
  have interchange : tensorModuleMap (dualModulePullbackMap f N hN) (𝟙 (F.obj M)) ≫
      tensorModuleMap (𝟙 _) (F.map g) =
      tensorModuleMap (𝟙 (F.obj (dualModule N))) (F.map g) ≫
        tensorModuleMap (dualModulePullbackMap f N hN) (𝟙 (F.obj N)) := by
    rw [← tensorModuleMap_comp, ← tensorModuleMap_comp]
    simp only [Category.comp_id, Category.id_comp]
  conv_rhs =>
    rw [← Category.assoc, interchange, Category.assoc, dualModulePullbackMap_evaluation f N hN]
  apply (cancel_epi e.hom).1
  have hm := pullbackTensorMap_naturality f (dualMap g) (𝟙 M)
  have hn := pullbackTensorMap_naturality f (𝟙 (dualModule N)) g
  change e.hom ≫ tensorModuleMap (F.map (dualMap g)) (𝟙 _) ≫ eM.inv ≫ _ ≫ _ =
    e.hom ≫ tensorModuleMap (𝟙 _) (F.map g) ≫ eN.inv ≫ _ ≫ _
  have hm' : e.hom ≫ tensorModuleMap (F.map (dualMap g)) (𝟙 _) =
      F.map (tensorModuleMap (dualMap g) (𝟙 M)) ≫ eM.hom := by
    rw [(Scheme.Modules.pullback f).map_id M] at hm
    exact hm.symm
  have hn' : e.hom ≫ tensorModuleMap (𝟙 _) (F.map g) =
      F.map (tensorModuleMap (𝟙 (dualModule N)) g) ≫ eN.hom := by
    rw [(Scheme.Modules.pullback f).map_id (dualModule N)] at hn
    exact hn.symm
  rw [← Category.assoc e.hom, hm', Category.assoc, eM.hom_inv_id_assoc]
  rw [← Category.assoc e.hom, hn', Category.assoc, eN.hom_inv_id_assoc]
  rw [← F.map_comp_assoc, ← F.map_comp_assoc, dualMap_evaluation]

/-- A normalized perfect pairing stays perfect after arbitrary scalar extension
of a finite projective module. This is the coefficient step for actual dual pullback. -/
private theorem baseChangeDualPairing_bijective
    {R T V W D E : Type u} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V]
    [AddCommGroup W] [Module T W] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module T E]
    (eM : (T ⊗[R] V) ≃ₗ[T] W) (eQ : (T ⊗[R] D) ≃ₗ[T] E)
    (eD : D ≃ₗ[R] Module.Dual R V) (c : E →ₗ[T] Module.Dual T W)
    (normal : ∀ d v, c (eQ ((1 : T) ⊗ₜ[R] d)) (eM ((1 : T) ⊗ₜ[R] v)) =
      algebraMap R T (eD d v)) : Function.Bijective c := by
  let e := eQ.symm.trans ((eD.baseChange R T D (Module.Dual R V)).trans
    ((MinimalRing.dualBaseChangeEquiv (R := R) (T := T) (M := V)).trans eM.symm.dualMap))
  have equal : c.comp eQ.toLinearMap = e.toLinearMap.comp eQ.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t d
    apply LinearMap.ext
    intro w
    obtain ⟨w, rfl⟩ := eM.surjective w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s v =>
      have hQ : eQ (t ⊗ₜ[R] d) = t • eQ ((1 : T) ⊗ₜ[R] d) := by
        rw [← eQ.map_smul]
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hM : eM (s ⊗ₜ[R] v) = s • eM ((1 : T) ⊗ₜ[R] v) := by
        rw [← eM.map_smul]
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change c (eQ (t ⊗ₜ[R] d)) (eM (s ⊗ₜ[R] v)) = e (eQ (t ⊗ₜ[R] d)) (eM (s ⊗ₜ[R] v))
      have right : e (eQ (t ⊗ₜ[R] d)) (eM (s ⊗ₜ[R] v)) =
          t • ((eD d v) • s) := by
        simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.baseChange_tmul, LinearEquiv.dualMap_apply]
        exact MinimalRing.dualBaseChangeMap_tmul t s (eD d) v
      rw [right, hQ, hM, c.map_smul, LinearMap.smul_apply,
        (c (eQ ((1 : T) ⊗ₜ[R] d))).map_smul, normal]
      simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
      ring
  have ce : c = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := eQ.surjective x
    exact LinearMap.congr_fun equal y
  rw [ce]
  exact e.bijective

/-- For quasi-coherent sheaves, an invertible map on an affine open's
actual sections is invertible after restriction to its affine chart. -/
private theorem moduleMap_restrict_isIso_of_affineSections {M N : X.Modules} (a : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (U : X.affineOpens)
    (ha : Function.Bijective (a.val.app (Opposite.op U.1)).hom) :
    IsIso ((Scheme.Modules.restrictFunctor U.property.fromSpec).map a) := by
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  let T := tilde.functor Γ(X, U.1)
  let a' := F.map a
  letI : IsIso (a.val.app (Opposite.op U.1)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ha
  letI : IsIso (G.map a') := IsIso.of_isIso_fac_right (affineModuleSectionsIso_naturality U.property a)
  letI : IsIso (F.obj M).fromTildeΓ := isIso_fromTildeΓ_iff.mpr (hM U)
  letI : IsIso (F.obj N).fromTildeΓ := isIso_fromTildeΓ_iff.mpr (hN U)
  have comm : T.map (G.map a') ≫ (F.obj N).fromTildeΓ =
      (F.obj M).fromTildeΓ ≫ a' := Scheme.Modules.fromTildeΓNatTrans.naturality a'
  exact IsIso.of_isIso_fac_left comm.symm

/-- The actual canonical dual comparison is invertible on every compatible affine chart. -/
private theorem dualModulePullbackMap_affine_bijective (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    Function.Bijective ((dualModulePullbackMap f M hM).val.app (Opposite.op V.1)).hom := by
  let R := Γ(X, U.1)
  let T := Γ(Y, V.1)
  letI : Algebra R T := (f.appLE U.1 V.1 inside).hom.toAlgebra
  let finite := affineSections_finiteLocallyFree M hM U
  letI := finite.finitePresentation
  letI := finite.projective
  let eM := affinePullbackSectionsEquiv f M hM.quasiCoherent U V inside
  let eQ := affinePullbackSectionsEquiv f (dualModule M) (dualModule_isQuasiCoherent M hM) U V inside
  let eD := dualAffineSectionsEquiv M hM U
  let eTarget := dualAffineSectionsEquiv ((Scheme.Modules.pullback f).obj M) hM.pullback V
  let c := eTarget.toLinearMap.comp ((dualModulePullbackMap f M hM).val.app (Opposite.op V.1)).hom
  have normalized (d : Γ(dualModule M, U.1)) (v : Γ(M, U.1)) :
      c (eQ ((1 : T) ⊗ₜ[R] d)) (eM ((1 : T) ⊗ₜ[R] v)) = algebraMap R T (eD d v) := by
    change moduleHomEval ((Scheme.Modules.pullback f).obj M) (unitModule Y) V.1
      ((dualModulePullbackMap f M hM).app V.1 (eQ ((1 : T) ⊗ₜ[R] d)))
      (eM ((1 : T) ⊗ₜ[R] v)) = _
    dsimp only [eQ, eM]
    rw [affinePullbackSectionsEquiv_unit f (dualModule M) (dualModule_isQuasiCoherent M hM) U V inside d,
      affinePullbackSectionsEquiv_unit f M hM.quasiCoherent U V inside v]
    exact dualModulePullbackMap_unit_evaluation_restrict f M hM U.1 V.1 inside d v
  have bijective := baseChangeDualPairing_bijective eM eQ eD c normalized
  change Function.Bijective (eTarget ∘ ((dualModulePullbackMap f M hM).val.app (Opposite.op V.1)).hom) at bijective
  exact (eTarget.bijective.of_comp_iff' _).mp bijective

/-- Finite projective affine dual base change proves invertibility of the canonical sheaf mate. -/
private theorem dualModulePullbackMap_isIso (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) : IsIso (dualModulePullbackMap f M hM) := by
  apply SchemeDescent.moduleMap_isIso_of_affineNeighborhoods
  intro y
  obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (f y)))
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (f ⁻¹ᵁ U.1).isOpen
  refine ⟨⟨V, hV⟩, hyV, ?_⟩
  exact moduleMap_restrict_isIso_of_affineSections (dualModulePullbackMap f M hM)
    (dualModule_isQuasiCoherent M hM).pullback
    (dualModule_isQuasiCoherent ((Scheme.Modules.pullback f).obj M) hM.pullback)
    ⟨V, hV⟩ (dualModulePullbackMap_affine_bijective f M hM U ⟨V, hV⟩ inside)

/-- Finite locally free duals commute with every scheme pullback. The forward
map is the tensor-Hom mate of pulled-back evaluation through the canonical
tensor and unit comparisons; affine finite projective base change proves
that this prescribed map is invertible. -/
def dualModulePullbackIso (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) :
    (Scheme.Modules.pullback f).obj (dualModule M) ≅
      dualModule ((Scheme.Modules.pullback f).obj M) := by
  letI := dualModulePullbackMap_isIso f M hM
  exact asIso (dualModulePullbackMap f M hM)

/-- The dual-pullback comparison intertwines the actual maps, not only the underlying objects. -/
theorem dualModulePullbackIso_naturality (f : Y ⟶ X) {M N : X.Modules}
    (g : M ⟶ N) (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) :
    (Scheme.Modules.pullback f).map (dualMap g) ≫ (dualModulePullbackIso f M hM).hom =
      (dualModulePullbackIso f N hN).hom ≫ dualMap ((Scheme.Modules.pullback f).map g) := by
  exact dualModulePullbackMap_naturality f g hM hN

/-- The fixed standard coordinate sheaf pulls back to the same fixed coordinates. -/
def freeModulePullbackIso (f : Y ⟶ X) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (freeModule X n) ≅ freeModule Y n :=
by
  let F := Opens.map f.base
  let G := Functor.fromPUnit.{0} (⊤ : X.Opens)
  letI : G.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  let e : G ⋙ F ≅ Functor.fromPUnit.{0} (⊤ : Y.Opens) :=
    NatIso.ofComponents (fun _ => eqToIso (by rfl))
  letI : (G ⋙ F).Final := (Functor.final_natIso_iff e).mpr inferInstance
  letI : F.Final := Functor.final_of_final_comp G F
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n))

/-- The actual affine section map of a finite locally free dual is surjective
exactly when the ordinary dual of the coefficient map is surjective. -/
private theorem dualMap_affineSections_surjective_iff {M N : X.Modules} (f : M ⟶ N)
    (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) (U : X.affineOpens) :
    Function.Surjective (((dualMap f).val.app (Opposite.op U.1)).hom) ↔
      Function.Surjective (LinearMap.dualMap (R := Γ(X, U.1))
        ((f.val.app (Opposite.op U.1)).hom)) := by
  let eM := dualAffineSectionsEquiv M hM U
  let eN := dualAffineSectionsEquiv N hN U
  have comm (a : (dualModule N).val.obj (Opposite.op U.1)) :
      eM (((dualMap f).val.app (Opposite.op U.1)).hom a) =
        LinearMap.dualMap (R := Γ(X, U.1)) ((f.val.app (Opposite.op U.1)).hom) (eN a) :=
    LinearMap.congr_fun (dualAffineSectionsEquiv_naturality f hM hN U) a
  constructor
  · intro h ψ
    obtain ⟨a, ha⟩ := h (eM.symm ψ)
    refine ⟨eN a, ?_⟩
    have equal := comm a
    rw [ha, LinearEquiv.apply_symm_apply] at equal
    exact equal.symm
  · intro h a
    obtain ⟨ψ, hψ⟩ := h (eM a)
    refine ⟨eN.symm ψ, ?_⟩
    apply eM.injective
    rw [comm, LinearEquiv.apply_symm_apply, hψ]

/-- Actual sheaf isomorphisms transport affine tilde presentations. -/
private theorem quasiCoherent_of_iso {M N : X.Modules} (e : M ≅ N)
    (hM : IsQuasiCoherentModule M) : IsQuasiCoherentModule N := by
  intro U
  obtain ⟨P, ⟨a⟩⟩ := hM U
  exact ⟨P, ⟨a ≪≫ (Scheme.Modules.restrictFunctor U.property.fromSpec).mapIso e⟩⟩

/-- Each individual standard output dual is quasi-coherent through its actual self-duality. -/
private theorem dualFreeModule_quasiCoherent (X : Scheme.{u}) (n : ℕ) :
    IsQuasiCoherentModule (dualModule (freeModule X n)) :=
  quasiCoherent_of_iso (freeModuleDualIso X n).symm
    (freeModule_isFiniteLocallyFree X n).quasiCoherent

variable {S : Type u} {Op : S → S → Type u} {p q : S → ℕ}

/-- Actual pullback of carrier, input, operation, and observation maps. -/
def pullbackSystem (f : Y ⟶ X) (A : LinearSystem X Op p q) : LinearSystem Y Op p q where
  carrier s := (Scheme.Modules.pullback f).obj (A.carrier s)
  input s := (freeModulePullbackIso f (p s)).inv ≫ (Scheme.Modules.pullback f).map (A.input s)
  operation e := (Scheme.Modules.pullback f).map (A.operation e)
  observe s := (Scheme.Modules.pullback f).map (A.observe s) ≫ (freeModulePullbackIso f (q s)).hom

/-- Typed-word evaluation commutes with actual scheme pullback. -/
theorem evaluate_pullbackSystem (f : Y ⟶ X) (A : LinearSystem X Op p q)
    {s t : S} (w : Word Op s t) :
    evaluate (pullbackSystem f A) w = (Scheme.Modules.pullback f).map (evaluate A w) := by
  induction w with
  | nil => exact (Scheme.Modules.pullback f).map_id _ |>.symm
  | snoc w e ih =>
    rw [evaluate_snoc, ih, evaluate_snoc, Functor.map_comp]
    rfl

/-- The source of all-word dual observation is the actual coproduct of individual output duals. -/
abbrev allDualOutputModule (X : Scheme.{u}) (Op : S → S → Type u) (q : S → ℕ) (s : S) :
    X.Modules := ∐ (fun w : OutputWord Op s => dualModule (freeModule X (q w.1)))

/-- The actual coproduct of individual short-word output duals. -/
abbrev boundedDualOutputModule (X : Scheme.{u}) (Op : S → S → Type u)
    (q : S → ℕ) (s : S) (d : ℕ) : X.Modules :=
  ∐ (fun w : ShortOutputWord Op s d => dualModule (freeModule X (q w.1.1)))

/-- The all-word dual-output source is the actual free sheaf on the separate
dual standard coordinates of every named output word. -/
private def allDualOutputFreeIso (s : S) :
    allDualOutputModule X Op q s ≅ SheafOfModules.free (R := X.ringCatSheaf)
      (Σ w : OutputWord Op s, ULift.{u} (Fin (q w.1))) :=
  Sigma.mapIso (fun w : OutputWord Op s => freeModuleDualIso X (q w.1)) ≪≫
    sigmaSigmaIso (fun w : OutputWord Op s => ULift.{u} (Fin (q w.1)))
      (fun _ _ => SheafOfModules.unit X.ringCatSheaf)

/-- The finite-word dual-output source is finite free on its actual dual coordinates. -/
private def boundedDualOutputFreeIso (s : S) (d : ℕ) :
    boundedDualOutputModule X Op q s d ≅ SheafOfModules.free (R := X.ringCatSheaf)
      (Σ w : ShortOutputWord Op s d, ULift.{u} (Fin (q w.1.1))) :=
  Sigma.mapIso (fun w : ShortOutputWord Op s d => freeModuleDualIso X (q w.1.1)) ≪≫
    sigmaSigmaIso (fun w : ShortOutputWord Op s d => ULift.{u} (Fin (q w.1.1)))
      (fun _ _ => SheafOfModules.unit X.ringCatSheaf)

/-- The all-word dual observation map is induced by each actual word's dual output map. -/
def allWordDualObservationMap (A : LinearSystem X Op p q) (s : S) :
    allDualOutputModule X Op q s ⟶ dualModule (A.carrier s) :=
  Sigma.desc (fun w => dualMap (evaluate A w.2 ≫ A.observe w.1))

/-- The corresponding coproduct map for the actual words of length at most `d`. -/
def boundedWordDualObservationMap (A : LinearSystem X Op p q) (s : S) (d : ℕ) :
    boundedDualOutputModule X Op q s d ⟶ dualModule (A.carrier s) :=
  Sigma.desc (fun w => dualMap (evaluate A w.1.2 ≫ A.observe w.1.1))

/-- The dual of the actual finite output product is the coproduct of its component duals. -/
def boundedDualOutputIso [Finite S] [∀ s t, Finite (Op s t)] (s : S) (d : ℕ) :
    boundedDualOutputModule X Op q s d ≅ dualModule (boundedOutputModule X Op q s d) := by
  exact dualFiniteProductIso (fun w : ShortOutputWord Op s d => freeModule X (q w.1.1))

/-- The finite-component comparison identifies the actual finite dual observation map. -/
theorem boundedDualOutputIso_observation [Finite S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (s : S) (d : ℕ) :
    (boundedDualOutputIso (X := X) (Op := Op) (q := q) s d).hom ≫
        dualMap (boundedObservationMap A s d) = boundedWordDualObservationMap A s d := by
  apply Sigma.hom_ext
  intro w
  rw [← Category.assoc]
  change (Sigma.ι (fun w : ShortOutputWord Op s d => dualModule (freeModule X (q w.1.1))) w ≫
      (dualFiniteProductIso (fun w : ShortOutputWord Op s d => freeModule X (q w.1.1))).hom) ≫
      dualMap (boundedObservationMap A s d) = _
  rw [ι_dualFiniteProductIso, ← dualMap_comp, boundedObservationMap_π]
  simp only [boundedWordDualObservationMap, Sigma.ι_desc]

/-- The finite locally free rank condition of Setting 23.7 is separate from the system data. -/
def HasRanks (A : LinearSystem X Op p q) (n : S → ℕ) : Prop :=
  ∀ s, IsFiniteLocallyFreeOfRank (A.carrier s) (n s)

/-- Setting 23.7 minimality is precisely the two all-word sheaf surjectivity conditions. -/
def IsMinimal (A : LinearSystem X Op p q) : Prop :=
  (∀ s, Epi (allWordReachMap A s)) ∧ (∀ s, Epi (allWordDualObservationMap A s))

/-- The affine coefficient system before choosing bases in its prescribed input sheaves. -/
private def sectionSystem (A : LinearSystem X Op p q) (U : X.Opens) :
    MinimalRing.LinearSystem (R := Γ(X, U)) Op
      (fun s => (A.carrier s).val.obj (Opposite.op U))
      (fun s => (freeModule X (p s)).val.obj (Opposite.op U)) where
  input s := ((A.input s).val.app (Opposite.op U)).hom
  operation e := ((A.operation e).val.app (Opposite.op U)).hom

/-- Observation in the actual coefficient modules of the prescribed output sheaves. -/
private def sectionObservation (A : LinearSystem X Op p q) (U : X.Opens) (s : S) :
    (A.carrier s).val.obj (Opposite.op U) →ₗ[Γ(X, U)]
      (freeModule X (q s)).val.obj (Opposite.op U) :=
  ((A.observe s).val.app (Opposite.op U)).hom

/-- Taking the actual coefficient modules preserves the evaluation of every named word. -/
private theorem evaluate_sectionSystem (A : LinearSystem X Op p q) (U : X.Opens)
    {s t : S} (w : Word Op s t) :
    MinimalRing.evaluate (sectionSystem A U) w = ((evaluate A w).val.app (Opposite.op U)).hom := by
  induction w with
  | nil => rfl
  | snoc w e ih => rw [MinimalRing.evaluate_snoc, ih]; rfl

/-- Affine coefficients of the actual all-word input coproduct retain every input word. -/
private def allInputCoefficientEquiv (U : X.affineOpens) (s : S) :
    (allInputModule X Op p s).val.obj (Opposite.op U.1) ≃ₗ[Γ(X, U.1)]
      (⨁ w : InputWord Op s, (freeModule X (p w.1)).val.obj (Opposite.op U.1)) := by
  classical
  exact coproductAffineSectionsEquiv U _ (fun w => (freeModule_isFiniteLocallyFree X (p w.1)).quasiCoherent)

/-- The finite-word version of the canonical affine input comparison. -/
private def boundedInputCoefficientEquiv (U : X.affineOpens) (s : S) (d : ℕ) :
    (boundedInputModule X Op p s d).val.obj (Opposite.op U.1) ≃ₗ[Γ(X, U.1)]
      (⨁ w : ShortInputWord Op s d, (freeModule X (p w.1.1)).val.obj (Opposite.op U.1)) := by
  classical
  exact coproductAffineSectionsEquiv U _ (fun w => (freeModule_isFiniteLocallyFree X (p w.1.1)).quasiCoherent)

/-- The actual all-word reach map is the ring reach map under the affine coproduct comparison. -/
private theorem allWordReachMap_coefficients (A : LinearSystem X Op p q) (U : X.affineOpens) (s : S) :
    ((allWordReachMap A s).val.app (Opposite.op U.1)).hom.comp
      (allInputCoefficientEquiv (X := X) (Op := Op) (p := p) U s).symm.toLinearMap =
        MinimalRing.allWordReachMap (sectionSystem A U.1) s := by
  classical
  simpa only [allWordReachMap, allInputCoefficientEquiv, MinimalRing.allWordReachMap,
    evaluate_sectionSystem] using
      coproductAffineSectionsEquiv_desc U (fun w : InputWord Op s => freeModule X (p w.1))
        (fun w => (freeModule_isFiniteLocallyFree X (p w.1)).quasiCoherent)
        (fun w => A.input w.1 ≫ evaluate A w.2)

/-- The actual finite-word reach map is the ring reach map on the same short words. -/
private theorem boundedWordReachMap_coefficients (A : LinearSystem X Op p q)
    (U : X.affineOpens) (s : S) (d : ℕ) :
    ((boundedWordReachMap A s d).val.app (Opposite.op U.1)).hom.comp
      (boundedInputCoefficientEquiv (X := X) (Op := Op) (p := p) U s d).symm.toLinearMap =
        MinimalRing.boundedWordReachMap (sectionSystem A U.1) s d := by
  classical
  simpa only [boundedWordReachMap, boundedInputCoefficientEquiv, MinimalRing.boundedWordReachMap,
    evaluate_sectionSystem] using
      coproductAffineSectionsEquiv_desc U (fun w : ShortInputWord Op s d => freeModule X (p w.1.1))
        (fun w => (freeModule_isFiniteLocallyFree X (p w.1.1)).quasiCoherent)
        (fun w => A.input w.1.1 ≫ evaluate A w.1.2)

/-- The finite product's affine coefficient comparison identifies the actual observation map. -/
private theorem boundedObservationMap_coefficients (A : LinearSystem X Op p q)
    (U : X.affineOpens) (s : S) (d : ℕ) :
    (productSectionsEquiv U.1 (fun w : ShortOutputWord Op s d => freeModule X (q w.1.1))).toLinearMap.comp
      ((boundedObservationMap A s d).val.app (Opposite.op U.1)).hom =
        MinimalRing.boundedObservationMap (sectionSystem A U.1) (sectionObservation A U.1) s d := by
  apply LinearMap.ext
  intro x
  funext w
  change (Pi.π (fun w : ShortOutputWord Op s d => freeModule X (q w.1.1)) w).val.app
    (Opposite.op U.1) ((boundedObservationMap A s d).val.app (Opposite.op U.1) x) = _
  simp only [MinimalRing.boundedObservationMap, LinearMap.pi_apply,
    LinearMap.comp_apply, evaluate_sectionSystem, sectionObservation]
  exact congrArg (fun f => f.val.app (Opposite.op U.1) x) (boundedObservationMap_π A s d w)

/-- Actual all-word output-dual sections are the direct sum of the individual dual sections. -/
private def allDualOutputCoefficientEquiv (U : X.affineOpens) (s : S) :
    (allDualOutputModule X Op q s).val.obj (Opposite.op U.1) ≃ₗ[Γ(X, U.1)]
      (⨁ w : OutputWord Op s, (dualModule (freeModule X (q w.1))).val.obj (Opposite.op U.1)) := by
  classical
  exact coproductAffineSectionsEquiv U _ (fun w => dualFreeModule_quasiCoherent X (q w.1))

/-- On affine coefficients, the sheaf all-word dual map is the existing direct-sum
dual-observation map after the separate finite-output dual comparisons. -/
private theorem allWordDualObservationMap_coefficients (A : LinearSystem X Op p q)
    (hA : ∀ s, IsFiniteLocallyFreeModule (A.carrier s)) (U : X.affineOpens) (s : S) :
    (dualAffineSectionsEquiv (A.carrier s) (hA s) U).toLinearMap.comp
      (((allWordDualObservationMap A s).val.app (Opposite.op U.1)).hom.comp
        (allDualOutputCoefficientEquiv (X := X) (Op := Op) (q := q) U s).symm.toLinearMap) =
    (MinimalRing.allWordDualObservationMap (sectionSystem A U.1) (sectionObservation A U.1) s).comp
      (DirectSum.lmap (fun w : OutputWord Op s =>
        (dualAffineSectionsEquiv (freeModule X (q w.1)) (freeModule_isFiniteLocallyFree X (q w.1)) U).toLinearMap)) := by
  classical
  dsimp only [allDualOutputCoefficientEquiv, allWordDualObservationMap]
  rw [coproductAffineSectionsEquiv_desc]
  apply DirectSum.linearMap_ext
  intro w
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lmap_lof,
    MinimalRing.allWordDualObservationMap]
  simp only [evaluate_sectionSystem]
  exact LinearMap.congr_fun
    (dualAffineSectionsEquiv_naturality (evaluate A w.2 ≫ A.observe w.1)
      (hA s) (freeModule_isFiniteLocallyFree X (q w.1)) U) a

/-- Changing the carrier and the fixed input/output coordinates by actual isomorphisms
preserves the two all-word surjectivity conditions. -/
private theorem isMinimal_iff_of_coordinates (A B : LinearSystem X Op p q)
    (e : ∀ s, A.carrier s ≅ B.carrier s)
    (ei : ∀ s, freeModule X (p s) ≅ freeModule X (p s))
    (eo : ∀ s, freeModule X (q s) ≅ freeModule X (q s))
    (hi : ∀ s, A.input s ≫ (e s).hom = (ei s).hom ≫ B.input s)
    (he : ∀ {s t} (a : Op s t), A.operation a ≫ (e t).hom = (e s).hom ≫ B.operation a)
    (ho : ∀ s, A.observe s ≫ (eo s).hom = (e s).hom ≫ B.observe s) :
    IsMinimal A ↔ IsMinimal B := by
  have hw {s t : S} (w : Word Op s t) : evaluate A w ≫ (e t).hom = (e s).hom ≫ evaluate B w := by
    induction w with
    | nil => simp only [evaluate_nil, Category.id_comp, Category.comp_id]
    | snoc w a ih =>
      rw [evaluate_snoc, evaluate_snoc, Category.assoc, he, ← Category.assoc, ih, Category.assoc]
  have reach (s : S) : allWordReachMap A s ≫ (e s).hom =
      (Sigma.mapIso (fun w : InputWord Op s => ei w.1)).hom ≫ allWordReachMap B s := by
    apply Sigma.hom_ext
    intro w
    change Sigma.ι (fun w : InputWord Op s => freeModule X (p w.1)) w ≫
      (allWordReachMap A s ≫ (e s).hom) =
        Sigma.ι (fun w : InputWord Op s => freeModule X (p w.1)) w ≫
          (Limits.Sigma.map (fun w : InputWord Op s => (ei w.1).hom) ≫ allWordReachMap B s)
    rw [ι_allWordReachMap_assoc, Sigma.ι_map_assoc]
    simp only [ι_allWordReachMap]
    rw [hw, ← Category.assoc, hi, Category.assoc]
  have obs (s : S) : allWordDualObservationMap B s ≫ (dualModuleIso (e s)).hom =
      (Sigma.mapIso (fun w : OutputWord Op s => dualModuleIso (eo w.1))).hom ≫
        allWordDualObservationMap A s := by
    apply Sigma.hom_ext
    intro w
    change Sigma.ι (fun w : OutputWord Op s => dualModule (freeModule X (q w.1))) w ≫
      (allWordDualObservationMap B s ≫ dualMap (e s).hom) =
      Sigma.ι (fun w : OutputWord Op s => dualModule (freeModule X (q w.1))) w ≫
        (Limits.Sigma.map (fun w : OutputWord Op s => dualMap (eo w.1).hom) ≫
          allWordDualObservationMap A s)
    rw [Sigma.ι_map_assoc]
    simp only [allWordDualObservationMap, Sigma.ι_desc_assoc, Sigma.ι_desc, ← dualMap_comp]
    congr 1
    rw [← Category.assoc, ← hw, Category.assoc, ← ho]
    rw [Category.assoc]
  change ((∀ s, Epi (allWordReachMap A s)) ∧ _) ↔ ((∀ s, Epi (allWordReachMap B s)) ∧ _)
  apply and_congr
  · apply forall_congr'
    intro s
    rw [← epi_comp_iff_of_isIso (allWordReachMap A s) (e s).hom, reach,
      epi_comp_iff_of_epi]
  · apply forall_congr'
    intro s
    rw [← epi_comp_iff_of_isIso (allWordDualObservationMap B s) (dualModuleIso (e s)).hom,
      obs, epi_comp_iff_of_epi]

/-- Associating two actual scheme pullbacks changes only invertible carrier and
fixed-coordinate comparisons, hence preserves all-word minimality. -/
private theorem isMinimal_pullback_comp_iff {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : LinearSystem X Op p q) :
    IsMinimal (pullbackSystem g (pullbackSystem f A)) ↔ IsMinimal (pullbackSystem (g ≫ f) A) := by
  let F := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  let coord (m : ℕ) : freeModule Z m ≅ freeModule Z m :=
    (freeModulePullbackIso g m).symm ≪≫ F.mapIso (freeModulePullbackIso f m).symm ≪≫
      c.app (freeModule X m) ≪≫ freeModulePullbackIso (g ≫ f) m
  apply isMinimal_iff_of_coordinates _ _ (fun s => c.app (A.carrier s))
    (fun s => coord (p s)) (fun s => coord (q s))
  · intro s
    have hc : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (A.input s)) ≫
        (c.app (A.carrier s)).hom =
      (c.app (freeModule X (p s))).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map (A.input s) :=
      c.hom.naturality (A.input s)
    dsimp only [pullbackSystem, coord, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [hc]
  · intro s t a
    exact c.hom.naturality (A.operation a)
  · intro s
    have hc : F.map ((Scheme.Modules.pullback f).map (A.observe s)) ≫
        (c.app (freeModule X (q s))).hom =
      (c.app (A.carrier s)).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map (A.observe s) :=
      c.hom.naturality (A.observe s)
    dsimp only [pullbackSystem, coord, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    change F.map ((Scheme.Modules.pullback f).map (A.observe s) ≫
      (freeModulePullbackIso f (q s)).hom) ≫ (freeModulePullbackIso g (q s)).hom ≫
      (freeModulePullbackIso g (q s)).inv ≫ F.map (freeModulePullbackIso f (q s)).inv ≫
      (c.app (freeModule X (q s))).hom ≫ (freeModulePullbackIso (g ≫ f) (q s)).hom = _
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← F.map_comp_assoc (freeModulePullbackIso f (q s)).hom (freeModulePullbackIso f (q s)).inv]
    rw [Iso.hom_inv_id, F.map_id, Category.id_comp]
    rw [← Category.assoc, hc, Category.assoc]

/-- Surjectivity at any fixed finite word length implies the two all-word
surjectivity conditions by the actual word-inclusion maps. -/
private theorem isMinimal_of_bounded [Finite S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (d : ℕ)
    (hreach : ∀ s, Epi (boundedWordReachMap A s d))
    (hobs : ∀ s, Epi (dualMap (boundedObservationMap A s d))) : IsMinimal A := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · letI : Epi (boundedWordReachMap A s d) := hreach s
    have : Epi (boundedInputToAll X Op p s d ≫ allWordReachMap A s) := by
      rw [boundedInputToAll_reach]
      infer_instance
    letI := this
    exact epi_of_epi (boundedInputToAll X Op p s d) _
  · let inc : boundedDualOutputModule X Op q s d ⟶ allDualOutputModule X Op q s :=
      Sigma.desc (fun w : ShortOutputWord Op s d =>
        Sigma.ι (fun w : OutputWord Op s => dualModule (freeModule X (q w.1))) w.1)
    have comm : inc ≫ allWordDualObservationMap A s = boundedWordDualObservationMap A s d := by
      apply Sigma.hom_ext
      intro w
      simp only [inc, allWordDualObservationMap, boundedWordDualObservationMap,
        Sigma.ι_desc_assoc, Sigma.ι_desc]
    letI : Epi (dualMap (boundedObservationMap A s d)) := hobs s
    have hepi : Epi ((boundedDualOutputIso (X := X) (Op := Op) (q := q) s d).hom ≫
        dualMap (boundedObservationMap A s d)) := inferInstance
    rw [boundedDualOutputIso_observation, ← comm] at hepi
    letI := hepi
    exact epi_of_epi inc _

/-- Lemma 23.8: all-word minimality is equivalent to the two actual finite-word surjections. -/
theorem isMinimal_iff_bounded [Fintype S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (n : S → ℕ) (hrank : HasRanks A n)
    (hpositive : 0 < ∑ s, n s) :
    IsMinimal A ↔
      (∀ s, Epi (boundedWordReachMap A s ((∑ t, n t) - 1))) ∧
        (∀ s, Epi (dualMap (boundedObservationMap A s ((∑ t, n t) - 1)))) := by
  classical
  constructor
  · intro h
    have localBounded (U : X.affineOpens) :
        (∀ s, Function.Surjective (MinimalRing.boundedWordReachMap (sectionSystem A U.1) s ((∑ t, n t) - 1))) ∧
        (∀ s, Function.Surjective (MinimalRing.boundedObservationMap (sectionSystem A U.1)
          (sectionObservation A U.1) s ((∑ t, n t) - 1)).dualMap) := by
      letI : ∀ s, Module.Finite Γ(X, U.1) ((A.carrier s).val.obj (Opposite.op U.1)) := fun s => by
        letI := (affineSections_finiteLocallyFree (A.carrier s) (hrank s).1 U).finitePresentation
        infer_instance
      letI : ∀ s, Module.Projective Γ(X, U.1) ((A.carrier s).val.obj (Opposite.op U.1)) := fun s =>
        (affineSections_finiteLocallyFree (A.carrier s) (hrank s).1 U).projective
      apply (MinimalRing.allWord_minimality_iff_bounded (sectionSystem A U.1)
        (sectionObservation A U.1) n (fun s p => affineSections_hasRank (A.carrier s) (n s) (hrank s) U p)
        hpositive).mp
      refine ⟨fun s => ?_, fun s => ?_⟩
      · letI : Epi (allWordReachMap A s) := h.1 s
        have hs := affineSections_surjective_of_epi (allWordReachMap A s)
          (allInputModule_quasiCoherent (X := X) (Op := Op) (p := p) s) (hrank s).1.quasiCoherent U
        have hc : Function.Surjective (((allWordReachMap A s).val.app (Opposite.op U.1)).hom.comp
            (allInputCoefficientEquiv (X := X) (Op := Op) (p := p) U s).symm.toLinearMap) :=
          hs.comp (allInputCoefficientEquiv (X := X) (Op := Op) (p := p) U s).symm.surjective
        rwa [allWordReachMap_coefficients] at hc
      · letI : Epi (allWordDualObservationMap A s) := h.2 s
        have hs := affineSections_surjective_of_epi (allWordDualObservationMap A s)
          (coproduct_quasiCoherent (fun w : OutputWord Op s => dualModule (freeModule X (q w.1)))
            (fun w => dualFreeModule_quasiCoherent X (q w.1)))
          (dualModule_finiteLocallyFreeOfRank (A.carrier s) (n s) (hrank s)).1.quasiCoherent U
        have hc : Function.Surjective
            ((dualAffineSectionsEquiv (A.carrier s) (hrank s).1 U).toLinearMap.comp
              (((allWordDualObservationMap A s).val.app (Opposite.op U.1)).hom.comp
                (allDualOutputCoefficientEquiv (X := X) (Op := Op) (q := q) U s).symm.toLinearMap)) :=
          (dualAffineSectionsEquiv (A.carrier s) (hrank s).1 U).surjective.comp
            (hs.comp (allDualOutputCoefficientEquiv (X := X) (Op := Op) (q := q) U s).symm.surjective)
        rw [allWordDualObservationMap_coefficients A (fun s => (hrank s).1)] at hc
        intro φ
        obtain ⟨x, hx⟩ := hc φ
        exact ⟨_, hx⟩
    refine ⟨fun s => ?_, fun s => ?_⟩
    · apply epi_of_affineSections_surjective
      intro U y
      obtain ⟨x, hx⟩ := (localBounded U).1 s y
      refine ⟨(boundedInputCoefficientEquiv (X := X) (Op := Op) (p := p) U s ((∑ t, n t) - 1)).symm x, ?_⟩
      exact LinearMap.congr_fun (boundedWordReachMap_coefficients A U s ((∑ t, n t) - 1)) x |>.trans hx
    · apply epi_of_affineSections_surjective
      intro U
      apply (dualMap_affineSections_surjective_iff (boundedObservationMap A s ((∑ t, n t) - 1))
        (hrank s).1 (boundedOutputModule_isFiniteLocallyFree s ((∑ t, n t) - 1)) U).mpr
      have hb := (localBounded U).2 s
      rw [← boundedObservationMap_coefficients A U s ((∑ t, n t) - 1)] at hb
      intro φ
      obtain ⟨ψ, hψ⟩ := hb φ
      exact ⟨LinearMap.dualMap (R := Γ(X, U.1))
        (productSectionsEquiv U.1 (fun w : ShortOutputWord Op s ((∑ t, n t) - 1) =>
          freeModule X (q w.1.1))).toLinearMap ψ, hψ⟩
  · rintro ⟨hreach, hobs⟩
    exact isMinimal_of_bounded A _ hreach hobs

/-- Finite locally free carrier ranks are preserved under every scheme pullback. -/
theorem HasRanks.pullback (f : Y ⟶ X) {A : LinearSystem X Op p q} {n : S → ℕ}
    (h : HasRanks A n) : HasRanks (pullbackSystem f A) n := by
  intro s
  exact (h s).pullback

/-- Pullback of the actual all-word reach map is the reach map of the pulled-back system,
after the canonical coproduct and fixed-coordinate comparisons. -/
private theorem allWordReachMap_epi_pullback (f : Y ⟶ X)
    (A : LinearSystem X Op p q) (s : S) (h : Epi (allWordReachMap A s)) :
    Epi (allWordReachMap (pullbackSystem f A) s) := by
  let F := Scheme.Modules.pullback f
  let e : allInputModule Y Op p s ≅ F.obj (allInputModule X Op p s) :=
    Sigma.mapIso (fun w : InputWord Op s => (freeModulePullbackIso f (p w.1)).symm) ≪≫
      asIso (sigmaComparison F (fun w : InputWord Op s => freeModule X (p w.1)))
  have comm : e.hom ≫ F.map (allWordReachMap A s) =
      allWordReachMap (pullbackSystem f A) s := by
    apply Sigma.hom_ext
    intro w
    change Sigma.ι (fun w : InputWord Op s => freeModule Y (p w.1)) w ≫
      (Limits.Sigma.map (fun w : InputWord Op s => (freeModulePullbackIso f (p w.1)).inv) ≫
        sigmaComparison F (fun w : InputWord Op s => freeModule X (p w.1))) ≫
          F.map (allWordReachMap A s) = _
    simp only [Category.assoc, Sigma.ι_map_assoc]
    rw [ι_comp_sigmaComparison_assoc F (fun w : InputWord Op s => freeModule X (p w.1)) w]
    rw [← F.map_comp]
    simp only [ι_allWordReachMap, evaluate_pullbackSystem]
    change (freeModulePullbackIso f (p w.1)).inv ≫ F.map (A.input w.1 ≫ evaluate A w.2) =
      ((freeModulePullbackIso f (p w.1)).inv ≫ F.map (A.input w.1)) ≫ F.map (evaluate A w.2)
    rw [Functor.map_comp, Category.assoc]
  letI : Epi (allWordReachMap A s) := h
  letI : Epi (F.map (allWordReachMap A s)) := F.map_epi _
  have hcomp : Epi (e.hom ≫ F.map (allWordReachMap A s)) := inferInstance
  rwa [comm] at hcomp

/-- All-word minimality is preserved under arbitrary scheme pullback. -/
theorem IsMinimal.pullback (f : Y ⟶ X) {A : LinearSystem X Op p q} {n : S → ℕ}
    (hrank : HasRanks A n) (h : IsMinimal A) : IsMinimal (pullbackSystem f A) := by
  rcases h with ⟨hreach, hobs⟩
  refine ⟨fun s => allWordReachMap_epi_pullback f A s (hreach s), fun s => ?_⟩
  let F := Scheme.Modules.pullback f
  let inputs := fun w : OutputWord Op s => dualModule (freeModule X (q w.1))
  let eFree := fun w : OutputWord Op s =>
    dualModulePullbackIso f (freeModule X (q w.1)) (freeModule_isFiniteLocallyFree X (q w.1)) ≪≫
      (dualModuleIso (freeModulePullbackIso f (q w.1))).symm
  let eAll : F.obj (allDualOutputModule X Op q s) ≅ allDualOutputModule Y Op q s :=
    (asIso (sigmaComparison F inputs)).symm ≪≫ Sigma.mapIso eFree
  let eCarrier := dualModulePullbackIso f (A.carrier s) (hrank s).1
  have comm : F.map (allWordDualObservationMap A s) ≫ eCarrier.hom =
      eAll.hom ≫ allWordDualObservationMap (pullbackSystem f A) s := by
    apply (cancel_epi (sigmaComparison F inputs)).1
    apply Sigma.hom_ext
    intro w
    simp only [ι_comp_sigmaComparison_assoc]
    conv_lhs => rw [← Category.assoc, ← F.map_comp]
    simp only [allWordDualObservationMap, Sigma.ι_desc]
    change F.map (dualMap (evaluate A w.2 ≫ A.observe w.1)) ≫ eCarrier.hom =
      F.map (Sigma.ι inputs w) ≫
        ((asIso (sigmaComparison F inputs)).inv ≫ (Sigma.mapIso eFree).hom) ≫
          allWordDualObservationMap (pullbackSystem f A) s
    simp only [Category.assoc, asIso_inv, map_ι_comp_inv_sigmaComparison_assoc]
    change F.map (dualMap (evaluate A w.2 ≫ A.observe w.1)) ≫ eCarrier.hom =
      Sigma.ι (fun w => F.obj (inputs w)) w ≫
        Limits.Sigma.map (fun w => (eFree w).hom) ≫ allWordDualObservationMap (pullbackSystem f A) s
    rw [Sigma.ι_map_assoc (fun w => (eFree w).hom) w]
    simp only [allWordDualObservationMap, Sigma.ι_desc]
    rw [dualModulePullbackIso_naturality f (evaluate A w.2 ≫ A.observe w.1)
      (hrank s).1 (freeModule_isFiniteLocallyFree X (q w.1))]
    change _ = (dualModulePullbackIso f (freeModule X (q w.1))
      (freeModule_isFiniteLocallyFree X (q w.1))).hom ≫
      dualMap (freeModulePullbackIso f (q w.1)).inv ≫
        dualMap (evaluate (pullbackSystem f A) w.2 ≫ (pullbackSystem f A).observe w.1)
    rw [← dualMap_comp]
    rw [evaluate_pullbackSystem]
    simp only [pullbackSystem, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Functor.map_comp]
  letI : Epi (allWordDualObservationMap A s) := hobs s
  letI : Epi (F.map (allWordDualObservationMap A s)) := F.map_epi _
  have hcomp : Epi (F.map (allWordDualObservationMap A s) ≫ eCarrier.hom) := inferInstance
  rw [comm] at hcomp
  letI := hcomp
  exact epi_of_epi eAll.hom _

/-- Local splitting is expressed by actual retractions on open neighborhoods. -/
def IsLocallySplitMono {M N : X.Modules} (g : M ⟶ N) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ r : N.restrict U.ι ⟶ M.restrict U.ι,
      (Scheme.Modules.restrictFunctor U.ι).map g ≫ r = 𝟙 (M.restrict U.ι)

/-- Lemma 23.8 yields actual local retractions of finite-word observation. -/
theorem IsMinimal.observation_locallySplit [Fintype S] [∀ s t, Finite (Op s t)]
    {A : LinearSystem X Op p q} {n : S → ℕ} (hrank : HasRanks A n)
    (hpositive : 0 < ∑ s, n s) (h : IsMinimal A) (s : S) :
    IsLocallySplitMono (boundedObservationMap A s ((∑ t, n t) - 1)) := by
  let d := (∑ t, n t) - 1
  let M := A.carrier s
  let N := boundedOutputModule X Op q s d
  let g : M ⟶ N := boundedObservationMap A s d
  have hM : IsFiniteLocallyFreeModule M := (hrank s).1
  have hN : IsFiniteLocallyFreeModule N := boundedOutputModule_isFiniteLocallyFree s d
  have hDM : IsQuasiCoherentModule (dualModule M) :=
    (dualModule_finiteLocallyFreeOfRank M (n s) (hrank s)).1.quasiCoherent
  have hDN : IsQuasiCoherentModule (dualModule N) :=
    quasiCoherent_of_iso
      ((boundedDualOutputFreeIso (X := X) (Op := Op) (q := q) s d).symm ≪≫
        boundedDualOutputIso s d) (freeSheaf_quasiCoherent _)
  have hg : Epi (dualMap g) := ((isMinimal_iff_bounded A n hrank hpositive).mp h).2 s
  intro x
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp hx
  refine ⟨U.1, hxU, ?_⟩
  have hs := (epi_iff_affineSections_surjective (dualMap g) hDN hDM).mp hg U
  have hdual := (dualMap_affineSections_surjective_iff g hM hN U).mp hs
  have hfinite := affineSections_finiteLocallyFree M hM U
  letI := hfinite.finitePresentation
  letI := hfinite.projective
  obtain ⟨r, hr⟩ := MinimalRing.exists_retraction_of_dualMap_surjective
    (R := Γ(X, U.1)) ((g.val.app (Opposite.op U.1)).hom) hdual
  let retraction := (affineLocalHomSectionsEquiv N M hN.quasiCoherent U).symm r
  refine ⟨retraction, ?_⟩
  apply (affineLocalHomSectionsEquiv M M hM.quasiCoherent U).injective
  rw [affineLocalHomSectionsEquiv_comp M N M hM.quasiCoherent hN.quasiCoherent U,
    affineLocalHomSectionsEquiv_restrict g hM.quasiCoherent,
    affineLocalHomSectionsEquiv_id M hM.quasiCoherent]
  change ((affineLocalHomSectionsEquiv N M hN.quasiCoherent U)
    ((affineLocalHomSectionsEquiv N M hN.quasiCoherent U).symm r)).comp _ = _
  rw [Equiv.apply_symm_apply]
  exact hr

/-- The actual underlying abelian-group stalk functor detects sheaf surjectivity. -/
def moduleStalkFunctor (X : Scheme.{u}) (x : X) : X.Modules ⥤ Ab.{u} :=
  Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x

/-- Actual stalk functors jointly reflect epimorphisms, by cancellation on germs
and the sheaf separation axiom. -/
theorem epi_of_moduleStalk_epi {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, Epi ((moduleStalkFunctor X x).map f)) : Epi f := by
  constructor
  intro P g k hg
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply TopCat.Presheaf.section_ext ⟨P.presheaf, P.isSheaf⟩ U
  intro x hx
  let F := moduleStalkFunctor X x
  letI : Epi (F.map f) := h x
  have equal : F.map g = F.map k := by
    apply (cancel_epi (F.map f)).1
    simpa only [← Functor.map_comp] using congrArg F.map hg
  have values := ConcreteCategory.congr_hom equal (N.presheaf.germ U x hx s)
  change ((TopCat.Presheaf.stalkFunctor Ab x).map g.mapPresheaf) (N.presheaf.germ U x hx s) =
    ((TopCat.Presheaf.stalkFunctor Ab x).map k.mapPresheaf) (N.presheaf.germ U x hx s) at values
  simpa only [TopCat.Presheaf.stalkFunctor_map_germ_apply] using values

/-- The point condition uses actual stalk surjectivity of the two finite-word maps. -/
def MinimalAt (A : LinearSystem X Op p q) (d : ℕ) (x : X) : Prop :=
  (∀ s, Epi ((moduleStalkFunctor X x).map (boundedWordReachMap A s d))) ∧
    (∀ s, Epi ((moduleStalkFunctor X x).map (dualMap (boundedObservationMap A s d))))

/-- Stalk-surjectivity of both finite-word maps everywhere gives actual all-word minimality. -/
private theorem isMinimal_of_forall_minimalAt [Finite S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (d : ℕ) (h : ∀ x : X, MinimalAt A d x) : IsMinimal A := by
  apply isMinimal_of_bounded A d
  · intro s
    exact epi_of_moduleStalk_epi _ (fun x => (h x).1 s)
  · intro s
    exact epi_of_moduleStalk_epi _ (fun x => (h x).2 s)

/-- The finite-word criterion is equivalent to its actual stalk formulation everywhere. -/
theorem isMinimal_iff_forall_minimalAt [Fintype S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (n : S → ℕ) (hrank : HasRanks A n)
    (hpositive : 0 < ∑ s, n s) :
    IsMinimal A ↔ ∀ x : X, MinimalAt A ((∑ s, n s) - 1) x := by
  constructor
  · intro h x
    have hb := (isMinimal_iff_bounded A n hrank hpositive).mp h
    refine ⟨fun s => ?_, fun s => ?_⟩
    · letI := hb.1 s
      exact epi_moduleStalk_of_epi _
        (coproduct_quasiCoherent _ (fun w : ShortInputWord Op s ((∑ s, n s) - 1) =>
          (freeModule_isFiniteLocallyFree X (p w.1.1)).quasiCoherent)) (hrank s).1.quasiCoherent x
    · letI := hb.2 s
      exact epi_moduleStalk_of_epi _
        (dualModule_isQuasiCoherent _ (boundedOutputModule_isFiniteLocallyFree s ((∑ s, n s) - 1)))
        (dualModule_isQuasiCoherent _ (hrank s).1) x
  · exact isMinimal_of_forall_minimalAt A _

/-- Lemma 23.8: the actual stalk-surjectivity condition is open.
The openness proof holds for every finite word bound `d`; `hpositive` is retained
for signature compatibility with the fixed `N - 1` minimality API. -/
theorem isOpen_minimalAt [Fintype S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (n : S → ℕ) (hrank : HasRanks A n)
    (hpositive : 0 < ∑ s, n s) : IsOpen {x : X | MinimalAt A ((∑ s, n s) - 1) x} := by
  let d := (∑ s, n s) - 1
  have hreach (s : S) : IsOpen {x : X |
      Epi ((moduleStalkFunctor X x).map (boundedWordReachMap A s d))} :=
    isOpen_moduleStalk_epi _
      (coproduct_quasiCoherent _ (fun w : ShortInputWord Op s d =>
        (freeModule_isFiniteLocallyFree X (p w.1.1)).quasiCoherent)) (hrank s).1
  have hobs (s : S) : IsOpen {x : X |
      Epi ((moduleStalkFunctor X x).map (dualMap (boundedObservationMap A s d)))} :=
    isOpen_moduleStalk_epi _
      (dualModule_isQuasiCoherent _ (boundedOutputModule_isFiniteLocallyFree s d))
      (dualModule_isFiniteLocallyFree _ (hrank s).1)
  have equal : {x : X | MinimalAt A d x} =
      (⋂ s, {x : X | Epi ((moduleStalkFunctor X x).map (boundedWordReachMap A s d))}) ∩
      (⋂ s, {x : X | Epi ((moduleStalkFunctor X x).map (dualMap (boundedObservationMap A s d)))}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, MinimalAt]
  change IsOpen {x : X | MinimalAt A d x}
  rw [equal]
  exact (isOpen_iInter_of_finite hreach).inter (isOpen_iInter_of_finite hobs)

/-- The minimal open subspace is built from the actual finite-word stalk condition. -/
def minimalLocus [Fintype S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (n : S → ℕ) (hrank : HasRanks A n)
    (hpositive : 0 < ∑ s, n s) : X.Opens :=
  ⟨{x : X | MinimalAt A ((∑ s, n s) - 1) x}, isOpen_minimalAt A n hrank hpositive⟩

/-- The finite reachability map pulls back through its actual coproduct coordinates. -/
private theorem boundedReach_pullback_stalk_iff (f : Y ⟶ X)
    (A : LinearSystem X Op p q) (s : S) (d : ℕ) (y : Y) :
    Epi ((moduleStalkFunctor Y y).map (boundedWordReachMap (pullbackSystem f A) s d)) ↔
      Epi ((moduleStalkFunctor Y y).map
        ((Scheme.Modules.pullback f).map (boundedWordReachMap A s d))) := by
  let F := Scheme.Modules.pullback f
  let e : boundedInputModule Y Op p s d ≅ F.obj (boundedInputModule X Op p s d) :=
    Sigma.mapIso (fun w : ShortInputWord Op s d => (freeModulePullbackIso f (p w.1.1)).symm) ≪≫
      asIso (sigmaComparison F (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)))
  have comm : e.hom ≫ F.map (boundedWordReachMap A s d) =
      boundedWordReachMap (pullbackSystem f A) s d := by
    apply Sigma.hom_ext
    intro w
    change Sigma.ι (fun w : ShortInputWord Op s d => freeModule Y (p w.1.1)) w ≫
      (Limits.Sigma.map (fun w : ShortInputWord Op s d => (freeModulePullbackIso f (p w.1.1)).inv) ≫
        sigmaComparison F (fun w : ShortInputWord Op s d => freeModule X (p w.1.1))) ≫
          F.map (boundedWordReachMap A s d) = _
    simp only [Category.assoc, Sigma.ι_map_assoc]
    rw [ι_comp_sigmaComparison_assoc F (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w]
    rw [← F.map_comp]
    simp only [ι_boundedWordReachMap, evaluate_pullbackSystem]
    change (freeModulePullbackIso f (p w.1.1)).inv ≫ F.map (A.input w.1.1 ≫ evaluate A w.1.2) =
      ((freeModulePullbackIso f (p w.1.1)).inv ≫ F.map (A.input w.1.1)) ≫ F.map (evaluate A w.1.2)
    rw [Functor.map_comp, Category.assoc]
  rw [← comm, Functor.map_comp, epi_comp_iff_of_epi]

/-- The finite dual observation pulls back through the actual component duals. -/
private theorem boundedDualObservation_pullback_stalk_iff (f : Y ⟶ X)
    (A : LinearSystem X Op p q) (n : S → ℕ) (hrank : HasRanks A n)
    (s : S) (d : ℕ) (y : Y) :
    Epi ((moduleStalkFunctor Y y).map
      (boundedWordDualObservationMap (pullbackSystem f A) s d)) ↔
      Epi ((moduleStalkFunctor Y y).map
        ((Scheme.Modules.pullback f).map (boundedWordDualObservationMap A s d))) := by
  let F := Scheme.Modules.pullback f
  let inputs := fun w : ShortOutputWord Op s d => dualModule (freeModule X (q w.1.1))
  let eFree := fun w : ShortOutputWord Op s d =>
    dualModulePullbackIso f (freeModule X (q w.1.1)) (freeModule_isFiniteLocallyFree X (q w.1.1)) ≪≫
      (dualModuleIso (freeModulePullbackIso f (q w.1.1))).symm
  let eAll : F.obj (boundedDualOutputModule X Op q s d) ≅ boundedDualOutputModule Y Op q s d :=
    (asIso (sigmaComparison F inputs)).symm ≪≫ Sigma.mapIso eFree
  let eCarrier := dualModulePullbackIso f (A.carrier s) (hrank s).1
  have comm : F.map (boundedWordDualObservationMap A s d) ≫ eCarrier.hom =
      eAll.hom ≫ boundedWordDualObservationMap (pullbackSystem f A) s d := by
    apply (cancel_epi (sigmaComparison F inputs)).1
    apply Sigma.hom_ext
    intro w
    simp only [ι_comp_sigmaComparison_assoc]
    conv_lhs => rw [← Category.assoc, ← F.map_comp]
    simp only [boundedWordDualObservationMap, Sigma.ι_desc]
    change F.map (dualMap (evaluate A w.1.2 ≫ A.observe w.1.1)) ≫ eCarrier.hom =
      F.map (Sigma.ι inputs w) ≫
        ((asIso (sigmaComparison F inputs)).inv ≫ (Sigma.mapIso eFree).hom) ≫
          boundedWordDualObservationMap (pullbackSystem f A) s d
    simp only [Category.assoc, asIso_inv, map_ι_comp_inv_sigmaComparison_assoc]
    change F.map (dualMap (evaluate A w.1.2 ≫ A.observe w.1.1)) ≫ eCarrier.hom =
      Sigma.ι (fun w => F.obj (inputs w)) w ≫
        Limits.Sigma.map (fun w => (eFree w).hom) ≫ boundedWordDualObservationMap (pullbackSystem f A) s d
    rw [Sigma.ι_map_assoc (fun w => (eFree w).hom) w]
    simp only [boundedWordDualObservationMap, Sigma.ι_desc]
    rw [dualModulePullbackIso_naturality f (evaluate A w.1.2 ≫ A.observe w.1.1)
      (hrank s).1 (freeModule_isFiniteLocallyFree X (q w.1.1))]
    change _ = (dualModulePullbackIso f (freeModule X (q w.1.1))
      (freeModule_isFiniteLocallyFree X (q w.1.1))).hom ≫
      dualMap (freeModulePullbackIso f (q w.1.1)).inv ≫
        dualMap (evaluate (pullbackSystem f A) w.1.2 ≫ (pullbackSystem f A).observe w.1.1)
    rw [← dualMap_comp, evaluate_pullbackSystem]
    simp only [pullbackSystem, Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.map_comp]
  have hc := congrArg (fun g => Epi ((moduleStalkFunctor Y y).map g)) comm
  simp only [Functor.map_comp, epi_comp_iff_of_isIso, epi_comp_iff_of_epi] at hc
  exact (iff_of_eq hc).symm

/-- Actual finite dual comparison identifies the two stalk-surjectivity formulations. -/
private theorem boundedDualObservation_stalk_iff [Finite S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (s : S) (d : ℕ) (x : X) :
    Epi ((moduleStalkFunctor X x).map (boundedWordDualObservationMap A s d)) ↔
      Epi ((moduleStalkFunctor X x).map (dualMap (boundedObservationMap A s d))) := by
  rw [← boundedDualOutputIso_observation A s d, Functor.map_comp, epi_comp_iff_of_epi]

/-- The open locus represents the minimality condition on every test morphism. -/
theorem isMinimal_pullback_iff [Fintype S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (n : S → ℕ) (hrank : HasRanks A n)
    (hpositive : 0 < ∑ s, n s) (f : Y ⟶ X) :
    IsMinimal (pullbackSystem f A) ↔ ∀ y : Y, f y ∈ minimalLocus A n hrank hpositive := by
  rw [isMinimal_iff_forall_minimalAt (pullbackSystem f A) n (hrank.pullback f) hpositive]
  change (∀ y : Y, MinimalAt (pullbackSystem f A) ((∑ s, n s) - 1) y) ↔
    ∀ y : Y, MinimalAt A ((∑ s, n s) - 1) (f y)
  apply forall_congr'
  intro y
  change ((∀ s, Epi ((moduleStalkFunctor Y y).map
      (boundedWordReachMap (pullbackSystem f A) s ((∑ s, n s) - 1)))) ∧ _) ↔ _
  apply and_congr
  · apply forall_congr'
    intro s
    exact (boundedReach_pullback_stalk_iff f A s _ y).trans
      (epi_pullback_stalk_iff f (boundedWordReachMap A s _)
        (coproduct_quasiCoherent _ (fun w : ShortInputWord Op s ((∑ s, n s) - 1) =>
          (freeModule_isFiniteLocallyFree X (p w.1.1)).quasiCoherent)) (hrank s).1 y)
  · apply forall_congr'
    intro s
    exact (boundedDualObservation_stalk_iff (pullbackSystem f A) s _ y).symm.trans
      ((boundedDualObservation_pullback_stalk_iff f A n hrank s _ y).trans
        ((epi_pullback_stalk_iff f (boundedWordDualObservationMap A s _)
          (coproduct_quasiCoherent _ (fun w : ShortOutputWord Op s ((∑ s, n s) - 1) =>
            dualModule_isQuasiCoherent _ (freeModule_isFiniteLocallyFree X (q w.1.1))))
          (dualModule_isFiniteLocallyFree _ (hrank s).1) y).trans
            (boundedDualObservation_stalk_iff A s _ (f y))))

/-- Minimality loci commute with arbitrary scheme pullback. -/
theorem minimalLocus_pullback [Fintype S] [∀ s t, Finite (Op s t)]
    (A : LinearSystem X Op p q) (n : S → ℕ) (hrank : HasRanks A n)
    (hpositive : 0 < ∑ s, n s) (f : Y ⟶ X) :
    minimalLocus (pullbackSystem f A) n (hrank.pullback f) hpositive =
      f ⁻¹ᵁ minimalLocus A n hrank hpositive := by
  ext y
  change y ∈ minimalLocus (pullbackSystem f A) n (hrank.pullback f) hpositive ↔
    f y ∈ minimalLocus A n hrank hpositive
  let a := Y.fromSpecResidueField y
  have left : IsMinimal (pullbackSystem a (pullbackSystem f A)) ↔
      y ∈ minimalLocus (pullbackSystem f A) n (hrank.pullback f) hpositive := by
    simpa only [a, Scheme.fromSpecResidueField_apply, forall_const] using
      isMinimal_pullback_iff (pullbackSystem f A) n (hrank.pullback f) hpositive a
  have right : IsMinimal (pullbackSystem (a ≫ f) A) ↔
      f y ∈ minimalLocus A n hrank hpositive := by
    simpa only [a, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, forall_const] using
      isMinimal_pullback_iff A n hrank hpositive (a ≫ f)
  exact left.symm.trans ((isMinimal_pullback_comp_iff f a A).trans right)

end

end SHIGURE.MinimalScheme
