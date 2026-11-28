import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Named finite free module sheaves and their actual sections

Finite coproducts of the structure sheaf agree with finite products. The
comparison with actual sections retains each named generator and the
linear maps selecting those generators; it requires no affine hypothesis.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u
variable {X : Scheme.{u}}

private abbrev sectionsFunctor (U : X.Opens) : X.Modules ⥤ Type u :=
  Scheme.Modules.toPresheaf X ⋙ (CategoryTheory.evaluation _ Ab).obj (op U) ⋙ CategoryTheory.forget Ab

/-- The underlying section functor preserves the limits used to evaluate sheaf products. -/
private instance sectionsFunctor_preservesLimits (U : X.Opens) :
    PreservesLimitsOfSize.{u, u} (sectionsFunctor U) := by
  let E := (CategoryTheory.evaluation X.Opensᵒᵖ Ab.{u}).obj (op U)
  letI : PreservesLimitsOfSize.{u, u} E := ⟨evaluation_preservesLimitsOfShape (op U)⟩
  letI : PreservesLimitsOfSize.{u, u} (E ⋙ CategoryTheory.forget Ab.{u}) :=
    comp_preservesLimits E (CategoryTheory.forget Ab.{u})
  exact comp_preservesLimits (Scheme.Modules.toPresheaf X) (E ⋙ CategoryTheory.forget Ab.{u})

/-- A finite product in the module-sheaf category supplies its canonical biproduct. -/
private instance freeSectionsHasBiproduct {J : Type u} [Finite J] (F : J → X.Modules) :
    HasBiproduct F := HasBiproduct.of_hasProduct F

/-- Evaluate a sheaf product as the native product of its underlying section sets. -/
private def productSectionsTypeIso (U : X.Opens) {J : Type u} (F : J → X.Modules) :
    (sectionsFunctor U).obj (∏ᶜ F) ≅ (∀ j, (sectionsFunctor U).obj (F j)) :=
  (isLimitOfHasProductOfPreservesLimit (sectionsFunctor U) F).conePointUniqueUpToIso
    (Types.productLimitCone (fun j => (sectionsFunctor U).obj (F j))).isLimit

/-- The evaluated product comparison has the original sheaf projection as each component. -/
private theorem productSectionsTypeIso_apply (U : X.Opens) {J : Type u} (F : J → X.Modules)
    (x : (∏ᶜ F).val.obj (op U)) (j : J) :
    (productSectionsTypeIso U F).hom x j = (Pi.π F j).val.app (op U) x :=
  congr_fun
    (IsLimit.conePointUniqueUpToIso_hom_comp (isLimitOfHasProductOfPreservesLimit (sectionsFunctor U) F)
      (Types.productLimitCone (fun j => (sectionsFunctor U).obj (F j))).isLimit ⟨j⟩) x

/-- Evaluation identifies sections of the actual sheaf product with the product of section modules. -/
def productSectionsEquiv (U : X.Opens) {J : Type u} (F : J → X.Modules) :
    (∏ᶜ F).val.obj (op U) ≃ₗ[Γ(X, U)] (∀ j, (F j).val.obj (op U)) := by
  let f : (∏ᶜ F).val.obj (op U) →ₗ[Γ(X, U)] (∀ j, (F j).val.obj (op U)) :=
    LinearMap.pi (fun j => ((Pi.π F j).val.app (op U)).hom)
  have h : (f : _ → _) = (productSectionsTypeIso U F).hom := by
    funext x j
    exact (productSectionsTypeIso_apply U F x j).symm
  exact LinearEquiv.ofBijective f (h ▸ (productSectionsTypeIso U F).toEquiv.bijective)

/-- The product comparison reads precisely the actual sheaf projection. -/
theorem productSectionsEquiv_apply (U : X.Opens) {J : Type u} (F : J → X.Modules)
    (x : (∏ᶜ F).val.obj (op U)) (j : J) :
    productSectionsEquiv U F x j = (Pi.π F j).val.app (op U) x := rfl

/-- Finite coproducts of actual sheaves have the expected product of section modules.
The comparison uses the canonical biproduct and retains every named summand. -/
def finiteCoproductSectionsEquiv (U : X.Opens) {J : Type u} [Finite J]
    (F : J → X.Modules) :
    (∐ F).val.obj (op U) ≃ₗ[Γ(X, U)] (∀ j, (F j).val.obj (op U)) := by
  let E : X.Modules ⥤ ModuleCat Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let e : ∐ F ≅ ∏ᶜ F := (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F
  exact (E.mapIso e).toLinearEquiv.trans (productSectionsEquiv U F)

/-- Sections of the prescribed finite free sheaf use its actual standard finite coordinates. -/
def freeModuleSheafSectionsEquiv (X : Scheme.{u}) (U : X.Opens) (n : ℕ) :
    (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))).val.obj (op U) ≃ₗ[Γ(X, U)] (Fin n → Γ(X, U)) := by
  let J := ULift.{u} (Fin n)
  let F : J → X.Modules := fun _ => SheafOfModules.unit X.ringCatSheaf
  let E : X.Modules ⥤ ModuleCat Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let e : SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) ≅ ∏ᶜ F :=
    (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F
  exact (E.mapIso e).toLinearEquiv.trans ((productSectionsEquiv U F).trans
    (LinearEquiv.funCongrLeft Γ(X, U) Γ(X, U) Equiv.ulift.symm))

/-- The actual finite free sheaf is also the finite product of the unit
sheaf. This canonical biproduct comparison preserves every named generator. -/
def freeSheafProductIso (X : Scheme.{u}) (m : ℕ) :
    SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m)) ≅ ∏ᶜ (fun _ : ULift.{u} (Fin m) =>
      SheafOfModules.unit X.ringCatSheaf) := by
  let F : ULift.{u} (Fin m) → X.Modules := fun _ => SheafOfModules.unit X.ringCatSheaf
  letI : HasBiproduct F := HasBiproduct.of_hasProduct F
  exact (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F

/-- The canonical finite-product comparison pairs each named generator
with exactly its matching coordinate projection. -/
theorem freeSheafProductIso_ι_π (X : Scheme.{u}) (m : ℕ)
    (a b : ULift.{u} (Fin m)) :
    SheafOfModules.ιFree (R := X.ringCatSheaf) a ≫ (freeSheafProductIso X m).hom ≫
      Pi.π (fun _ : ULift.{u} (Fin m) => SheafOfModules.unit X.ringCatSheaf) b =
        if a = b then 𝟙 _ else 0 := by
  classical
  let F : ULift.{u} (Fin m) → X.Modules := fun _ => SheafOfModules.unit X.ringCatSheaf
  letI : HasBiproduct F := HasBiproduct.of_hasProduct F
  simp only [freeSheafProductIso, Iso.trans_hom, Iso.symm_hom,
    biproduct.isoCoproduct_inv, biproduct.isoProduct_hom,
    SheafOfModules.ιFree, Category.assoc, Pi.lift_π]
  rw [← Category.assoc, Sigma.ι_desc, biproduct.ι_π]
  split_ifs with h
  · subst b
    rfl
  · rfl

/-- The section coordinates of each original free generator are its
standard coordinate vector; this fixes the comparison used by charts. -/
theorem freeModuleSheafSectionsEquiv_ιFree (X : Scheme.{u}) (U : X.Opens) (m : ℕ)
    (a : Fin m) (r : Γ(X, U)) :
    freeModuleSheafSectionsEquiv X U m
      ((SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin m))).val.app (.op U) r) =
        Pi.single a r := by
  classical
  ext b
  have pairing := freeSheafProductIso_ι_π X m
    (⟨a⟩ : ULift.{u} (Fin m)) (⟨b⟩ : ULift.{u} (Fin m))
  have value := congrArg (fun g : SheafOfModules.unit X.ringCatSheaf ⟶
      SheafOfModules.unit X.ringCatSheaf => g.val.app (.op U) r) pairing
  change freeModuleSheafSectionsEquiv X U m
    ((SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin m))).val.app (.op U) r) b = _ at value
  by_cases h : a = b
  · subst b
    rw [if_pos rfl] at value
    change _ = r at value
    rw [Pi.single_eq_same]
    exact value
  · have hLift : (⟨a⟩ : ULift.{u} (Fin m)) ≠ ⟨b⟩ := fun he => h (congrArg ULift.down he)
    rw [if_neg hLift] at value
    change _ = 0 at value
    rw [Pi.single_eq_of_ne (Ne.symm h)]
    exact value


/-- A map of named finite generators sends each original coordinate
vector to the vector with the corresponding new generator name. -/
theorem freeModuleSheafSectionsEquiv_freeMap (X : Scheme.{u}) (U : X.Opens)
    {m n : ℕ} (j : Fin n → Fin m) (a : Fin n) :
    freeModuleSheafSectionsEquiv X U m
      ((SheafOfModules.freeMap (R := X.ringCatSheaf)
        (fun x : ULift.{u} (Fin n) => (⟨j x.down⟩ : ULift.{u} (Fin m)))).val.app (.op U)
          ((freeModuleSheafSectionsEquiv X U n).symm (Pi.single a 1))) =
      Pi.single (j a) 1 := by
  classical
  rw [← freeModuleSheafSectionsEquiv_ιFree X U n a 1, LinearEquiv.symm_apply_apply]
  change freeModuleSheafSectionsEquiv X U m
    ((SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin n)) ≫
      SheafOfModules.freeMap (R := X.ringCatSheaf)
        (fun x : ULift.{u} (Fin n) => (⟨j x.down⟩ : ULift.{u} (Fin m)))).val.app (.op U)
          (1 : Γ(X, U))) = _
  rw [SheafOfModules.ιFree_freeMap (R := X.ringCatSheaf)
    (fun x : ULift.{u} (Fin n) => (⟨j x.down⟩ : ULift.{u} (Fin m)))
      (⟨a⟩ : ULift.{u} (Fin n))]
  exact freeModuleSheafSectionsEquiv_ιFree X U m (j a) 1

/-- Evaluation of the actual free-sheaf generator map is exactly the
coefficient linear-combination map on the named selected columns. -/
theorem freeModuleSheafSectionsEquiv_freeMap_linearMap (X : Scheme.{u}) (U : X.Opens)
    {m n : ℕ} (j : Fin n → Fin m) :
    (freeModuleSheafSectionsEquiv X U m).toLinearMap.comp
      (((SheafOfModules.freeMap (R := X.ringCatSheaf)
        (fun x : ULift.{u} (Fin n) => (⟨j x.down⟩ : ULift.{u} (Fin m)))).val.app (.op U)).hom.comp
          (freeModuleSheafSectionsEquiv X U n).symm.toLinearMap) =
      Fintype.linearCombination Γ(X, U) (fun a => Pi.single (j a) 1) := by
  classical
  apply (Pi.basisFun Γ(X, U) (Fin n)).ext
  intro a
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.basisFun_apply,
    Fintype.linearCombination_apply_single, one_smul] using
      freeModuleSheafSectionsEquiv_freeMap X U j a

/-- The original finite free sheaf on a spectrum is the associated sheaf
of the standard coefficient module, with the same named basis. -/
def freeModuleSheafAffineIso (R : CommRingCat.{u}) (m : ℕ) :
    SheafOfModules.free (R := (Spec R).ringCatSheaf) (ULift.{u} (Fin m)) ≅
      tilde (ModuleCat.of R (Fin m → R)) :=
  (tildeFinsupp (ULift.{u} (Fin m))).symm ≪≫
    (tilde.functor R).mapIso
      ((Finsupp.linearEquivFunOnFinite R R (ULift.{u} (Fin m))).trans
        (LinearEquiv.piCongrLeft R (fun _ : Fin m => R) Equiv.ulift)).toModuleIso

/-- The named finite free source commutes with arbitrary scheme
pullback, including coefficient changes which are not flat. -/
def freeModuleSheafPullbackIso {Y : Scheme.{u}} (f : Y ⟶ X) (m : ℕ) :
    (Scheme.Modules.pullback f).obj
        (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ≅
      SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin m)) := by
  letI : (TopologicalSpace.Opens.map f.base).Final := ⟨fun U => by
    let T : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
      StructuredArrow.mk (homOfLE (show U ≤ f ⁻¹ᵁ (⊤ : X.Opens) from by simp))
    exact isConnected_of_isTerminal (StructuredArrow U (TopologicalSpace.Opens.map f.base)) (x := T)
      { lift := fun A => StructuredArrow.homMk (homOfLE le_top)
        uniq := fun A m _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }⟩
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin m))

end
end SHIGURE.SchemeDescent
