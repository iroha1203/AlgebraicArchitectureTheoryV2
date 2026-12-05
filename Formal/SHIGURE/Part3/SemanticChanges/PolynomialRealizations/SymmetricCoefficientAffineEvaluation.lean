import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientAffineSections
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientPullback

/-! # Actual affine coefficient evaluation agrees with the independent natural map

Implementation notes: fixed-input evaluation is linear in the actual coefficient.
Equality is proved on output tensors, direct-sum inclusions and actual pure
symmetric tensors, then extended to every coefficient. The semantic side is
the existing all-algebra `NaturalMap`; no equality or evaluation certificate
is assumed from a coefficient or a family.
-/

universe u v w z
noncomputable section
namespace SHIGURE.PolynomialRealizations

open scoped Classical TensorProduct
open ConstrainedChanges.PolynomialNaturalMaps

/-- Tensor, direct-sum and symmetric pure generators determine every intrinsic coefficient linear map. -/
private theorem coefficientLinearMap_ext
    {R : Type u} [CommRing R]
    {E : Type v} [AddCommGroup E] [Module R E]
    {F : Type w} [AddCommGroup F] [Module R F]
    {N : Type z} [AddCommGroup N] [Module R N] {d : ℕ}
    {L K : SymmetricCoefficientModule R E F d →ₗ[R] N}
    (h : ∀ (y : F) (i : Fin (d + 1))
      (a : ULift.{u} (Fin i.val) → Module.Dual R E),
      L (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun j => SymmetricDegree R (Module.Dual R E) j.val) i (SymmetricPower.tprod R a)) =
      K (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun j => SymmetricDegree R (Module.Dual R E) j.val) i (SymmetricPower.tprod R a))) :
    L = K := by
  apply TensorProduct.ext'
  intro y t
  have hy : L.comp (TensorProduct.mk R F (BoundedSymmetricDual R E d) y) =
      K.comp (TensorProduct.mk R F (BoundedSymmetricDual R E d) y) := by
    apply DirectSum.linearMap_ext
    intro i
    apply symPowerLinearMap_ext
    intro a
    exact h y i a
  exact DFunLike.congr_fun hy t

/-- Componentwise linear equivalences preserve the original direct-sum inclusion. -/
private theorem directSum_basis_congr_lof
    {R : Type*} [Semiring R] {J : Type*} [DecidableEq J] {M N : J → Type*}
    [∀ j, AddCommMonoid (M j)] [∀ j, AddCommMonoid (N j)]
    [∀ j, Module R (M j)] [∀ j, Module R (N j)]
    (e : ∀ j, M j ≃ₗ[R] N j) (j : J) (x : M j) :
    DirectSum.congrLinearEquiv e (DirectSum.lof R J M j x) =
      DirectSum.lof R J N j (e j x) := by
  change DirectSum.lmap (fun j => (e j).toLinearMap) (DirectSum.lof R J M j x) = _
  exact DirectSum.lmap_lof _ j x

section Modules

variable {R : Type u} [CommRing R]
  {E : Type v} [AddCommGroup E] [Module R E]
  {F : Type w} [AddCommGroup F] [Module R F]
  {ι κ : Type u} [Finite ι] [Finite κ]

/-- Restrict the existing polynomial evaluation to the actual bounded-degree submodule. -/
private def boundedPolynomialAt (d : ℕ) (m : ι → R) :
    MvPolynomial.restrictTotalDegree ι R d →ₗ[R] R :=
  (MvPolynomial.aeval m).toLinearMap.comp (MvPolynomial.restrictTotalDegree ι R d).subtype

/-- Fixed-input evaluation in a basis is linear in the original intrinsic coefficient module. -/
def symmetricCoefficientBasisEvaluation (bE : Module.Basis ι R E)
    (bF : Module.Basis κ R F) (d : ℕ) (m : E) :
    SymmetricCoefficientModule R E F d →ₗ[R] F :=
  bF.equivFun.symm.toLinearMap.comp
    ((LinearMap.pi fun j : κ =>
      (boundedPolynomialAt d (bE.equivFun m)).comp (LinearMap.proj j)).comp
        (symmetricCoefficientBasisPolynomialEquiv bE bF d).toLinearMap)

/-- The linear evaluation map evaluates precisely the existing independent all-algebra family. -/
theorem symmetricCoefficientBasisEvaluation_natural (bE : Module.Basis ι R E)
    (bF : Module.Basis κ R F) (d : ℕ) (m : E)
    (c : SymmetricCoefficientModule R E F d) :
    symmetricCoefficientBasisEvaluation bE bF d m c =
      bF.equivFun.symm
        ((symmetricCoefficientBasisNaturalEquiv bE bF d c).val.app R (bE.equivFun m)) := rfl

/-- Basis transport changes the original output covariantly and actual dual factors contravariantly. -/
private theorem symmetricCoefficientBasisEquiv_generator (bE : Module.Basis ι R E)
    (bF : Module.Basis κ R F) (d : ℕ) (i : Fin (d + 1)) (y : F)
    (a : ULift.{u} (Fin i.val) → Module.Dual R E) :
    symmetricCoefficientBasisEquiv bE bF d
      (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun j => SymmetricDegree R (Module.Dual R E) j.val) i (SymmetricPower.tprod R a)) =
      boundedSymmetricGenerator R ι κ d i (bF.equivFun y)
        (fun k => bE.equivFun.symm.dualMap (a k)) := by
  change TensorProduct.congr bF.equivFun
    (DirectSum.congrLinearEquiv fun j : Fin (d + 1) =>
      symPowerCongr (ι := ULift.{u} (Fin j.val)) bE.equivFun.symm.dualMap)
      (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun j => SymmetricDegree R (Module.Dual R E) j.val) i (SymmetricPower.tprod R a)) = _
  rw [TensorProduct.congr_tmul, directSum_basis_congr_lof]
  change bF.equivFun y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
    (fun j => SymmetricDegree R (Module.Dual R (ι → R)) j.val) i
    (symPowerMap bE.equivFun.symm.dualMap.toLinearMap (SymmetricPower.tprod R a)) = _
  rw [symPowerMap_tprod]
  rfl

/-- Pure intrinsic coefficients evaluate by the original dual functionals and original output vector. -/
theorem symmetricCoefficientBasisEvaluation_generator (bE : Module.Basis ι R E)
    (bF : Module.Basis κ R F) (d : ℕ) (m : E) (i : Fin (d + 1)) (y : F)
    (a : ULift.{u} (Fin i.val) → Module.Dual R E) :
    symmetricCoefficientBasisEvaluation bE bF d m
      (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun j => SymmetricDegree R (Module.Dual R E) j.val) i (SymmetricPower.tprod R a)) =
      (∏ k, a k m) • y := by
  rw [symmetricCoefficientBasisEvaluation_natural]
  apply bF.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change (symmetricCoefficientNaturalEquiv R ι κ d
    (symmetricCoefficientBasisEquiv bE bF d
      (y ⊗ₜ[R] DirectSum.lof R _ _ i (SymmetricPower.tprod R a)))).val.app R
        (bE.equivFun m) j = _
  rw [symmetricCoefficientBasisEquiv_generator, symmetricCoefficientNaturalEquiv_generator_self]
  simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

end Modules

section Sheaves

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent MinimalScheme

variable {X : Scheme.{u}}

/-- On an actual free affine chart, the original sheaf evaluation is the original intrinsic-module evaluation. -/
theorem coefficientEvaluationMap_affine (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ)
    (x : unitModule X ⟶ E)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    (coefficientEvaluationMap E F d x).val.app (op U.1) c =
      symmetricCoefficientBasisEvaluation bE bF d
        (x.val.app (op U.1) (1 : Γ(X, U.1)))
          (symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d c) := by
  let e := symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
  let L := ((coefficientEvaluationMap E F d x).val.app (op U.1)).hom.comp e.symm.toLinearMap
  let K := symmetricCoefficientBasisEvaluation bE bF d (x.val.app (op U.1) (1 : Γ(X, U.1)))
  have h : L = K := by
    apply coefficientLinearMap_ext
    intro y i a
    let aU := fun k => (dualAffineSectionsEquiv E hE U).symm (a k)
    have hp : e.symm (y ⊗ₜ[Γ(X, U.1)] DirectSum.lof Γ(X, U.1) (Fin (d + 1))
        (fun j => SymmetricDegree Γ(X, U.1)
          (Module.Dual Γ(X, U.1) (E.val.obj (op U.1))) j.val) i
          (SymmetricPower.tprod Γ(X, U.1) a)) =
        symmetricCoefficientPure E F d i (op U.1) y aU := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      change _ = symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
        (symmetricCoefficientPure E F d i (op U.1) y aU)
      rw [symmetricCoefficientSheaf_affineSectionEquiv_pure]
      simp only [aU, LinearEquiv.apply_symm_apply]
    change (coefficientEvaluationMap E F d x).val.app (op U.1)
      (e.symm (y ⊗ₜ[Γ(X, U.1)] DirectSum.lof Γ(X, U.1) _ _ i
        (SymmetricPower.tprod Γ(X, U.1) a))) = K _
    rw [hp, coefficientEvaluationMap_pure]
    change _ = symmetricCoefficientBasisEvaluation bE bF d
      (x.val.app (op U.1) (1 : Γ(X, U.1)))
        (y ⊗ₜ[Γ(X, U.1)] DirectSum.lof Γ(X, U.1) _ _ i (SymmetricPower.tprod Γ(X, U.1) a))
    rw [symmetricCoefficientBasisEvaluation_generator]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    change (dualAffineSectionsEquiv E hE U ((dualAffineSectionsEquiv E hE U).symm (a k)))
      (x.val.app (op U.1) (1 : Γ(X, U.1))) = _
    rw [LinearEquiv.apply_symm_apply]
  have hc := DFunLike.congr_fun h (e c)
  change (coefficientEvaluationMap E F d x).val.app (op U.1) (e.symm (e c)) = _ at hc
  rw [LinearEquiv.symm_apply_apply] at hc
  exact hc

/-- Whole actual affine coefficient sections evaluate as their existing independent all-algebra natural maps. -/
theorem coefficientEvaluationMap_freeChartNatural (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ)
    (x : unitModule X ⟶ E)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    (coefficientEvaluationMap E F d x).val.app (op U.1) c =
      bF.equivFun.symm
        ((symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c).val.app
          Γ(X, U.1) (bE.equivFun (x.val.app (op U.1) (1 : Γ(X, U.1))))) := by
  rw [coefficientEvaluationMap_affine E F hE hF U bE bF,
    symmetricCoefficientBasisEvaluation_natural]
  rfl

end Sheaves
section AlgebraEvaluation

/-- Restriction of scalars extends the same actual pure-generator criterion to arbitrary ring homomorphisms. -/
private theorem coefficientSemilinearMap_ext
    {R A : Type u} [CommRing R] [CommRing A] (α : R →+* A)
    {E : Type v} [AddCommGroup E] [Module R E]
    {F : Type w} [AddCommGroup F] [Module R F]
    {N : Type z} [AddCommGroup N] [Module A N] {d : ℕ}
    {L K : SymmetricCoefficientModule R E F d →ₛₗ[α] N}
    (h : ∀ (y : F) (i : Fin (d + 1))
      (a : ULift.{u} (Fin i.val) → Module.Dual R E),
      L (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun j => SymmetricDegree R (Module.Dual R E) j.val) i (SymmetricPower.tprod R a)) =
      K (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun j => SymmetricDegree R (Module.Dual R E) j.val) i (SymmetricPower.tprod R a))) :
    L = K := by
  letI : Module R N := Module.compHom N α
  let L' : SymmetricCoefficientModule R E F d →ₗ[R] N :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := L.map_smulₛₗ }
  let K' : SymmetricCoefficientModule R E F d →ₗ[R] N :=
    { toFun := K
      map_add' := K.map_add
      map_smul' := K.map_smulₛₗ }
  have hh : L' = K' := coefficientLinearMap_ext h
  apply LinearMap.ext
  intro c
  exact DFunLike.congr_fun hh c

/-- The native polynomial eval₂ map is semilinear over its supplied coefficient homomorphism. -/
private def polynomialAtSemilinear {R A : Type u} [CommRing R] [CommRing A]
    {ι : Type u} (α : R →+* A) (m : ι → A) : MvPolynomial ι R →ₛₗ[α] A where
  toFun := MvPolynomial.eval₂Hom α m
  map_add' := map_add _
  map_smul' r p := by
    change MvPolynomial.eval₂Hom α m (r • p) = α r * MvPolynomial.eval₂Hom α m p
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C]

variable {R A : Type u} [CommRing R] [CommRing A]
  {E : Type v} [AddCommGroup E] [Module R E]
  {F : Type w} [AddCommGroup F] [Module R F]
  {ι κ : Type u} [Finite ι] [Finite κ]

/-- Evaluate original free-chart coefficient polynomials after an arbitrary coefficient homomorphism. -/
def symmetricCoefficientBasisAlgebraEvaluation (bE : Module.Basis ι R E)
    (bF : Module.Basis κ R F) (d : ℕ) (α : R →+* A) (m : ι → A) :
    SymmetricCoefficientModule R E F d →ₛₗ[α] (κ → A) := by
  let q := fun j : κ => (polynomialAtSemilinear α m).comp
    ((MvPolynomial.restrictTotalDegree ι R d).subtype.comp
      ((LinearMap.proj j).comp (symmetricCoefficientBasisPolynomialEquiv bE bF d).toLinearMap))
  exact
    { toFun := fun c j => q j c
      map_add' := fun c c' => funext (fun j => (q j).map_add c c')
      map_smul' := fun r c => funext (fun j => (q j).map_smulₛₗ r c) }

/-- The semilinear readout is the pre-existing independent family on the whole coefficient algebra. -/
theorem symmetricCoefficientBasisAlgebraEvaluation_natural (bE : Module.Basis ι R E)
    (bF : Module.Basis κ R F) (d : ℕ) (α : R →+* A) (m : ι → A)
    (c : SymmetricCoefficientModule R E F d) :
    letI : Algebra R A := α.toAlgebra
    symmetricCoefficientBasisAlgebraEvaluation bE bF d α m c =
      (symmetricCoefficientBasisNaturalEquiv bE bF d c).val.app A m := rfl

/-- An actual basis vector is recovered from the standard coordinate unit without a nonzero-ring assumption. -/
private theorem basisCoordinate_inverse_unit (b : Module.Basis ι R E) (i : ι) :
    b.equivFun.symm (Pi.basisFun R ι i) = b i := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  simp only [Pi.basisFun_apply, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- Over every coefficient algebra, a pure coefficient is the product of scalar-extended actual dual forms. -/
theorem symmetricCoefficientBasisAlgebraEvaluation_generator [Fintype ι]
    (bE : Module.Basis ι R E) (bF : Module.Basis κ R F) (d : ℕ)
    (α : R →+* A) (m : ι → A) (i : Fin (d + 1)) (y : F)
    (a : ULift.{u} (Fin i.val) → Module.Dual R E) (j : κ) :
    symmetricCoefficientBasisAlgebraEvaluation bE bF d α m
      (y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
        (fun k => SymmetricDegree R (Module.Dual R E) k.val) i (SymmetricPower.tprod R a)) j =
      α (bF.equivFun y j) * ∏ k, ∑ l, α (a k (bE l)) * m l := by
  letI : Algebra R A := α.toAlgebra
  rw [symmetricCoefficientBasisAlgebraEvaluation_natural]
  change (symmetricCoefficientNaturalEquiv R ι κ d
    (symmetricCoefficientBasisEquiv bE bF d
      (y ⊗ₜ[R] DirectSum.lof R _ _ i (SymmetricPower.tprod R a)))).val.app A m j = _
  rw [symmetricCoefficientBasisEquiv_generator, symmetricCoefficientNaturalEquiv_generator_linear_forms]
  simp only [RingHom.algebraMap_toAlgebra, LinearEquiv.dualMap_apply, basisCoordinate_inverse_unit]

/-- Transport a semilinear map through actual linear equivalences while keeping its carriers abstract. -/
private def conjugateSemilinear
    {R A : Type u} [CommRing R] [CommRing A] {α : R →+* A}
    {C M : Type*} [AddCommGroup C] [AddCommGroup M] [Module R C] [Module R M]
    {D N : Type*} [AddCommGroup D] [AddCommGroup N] [Module A D] [Module A N]
    (e : C ≃ₗ[R] M) (p : C →ₛₗ[α] D) (q : D ≃ₗ[A] N) : M →ₛₗ[α] N :=
  q.toLinearMap.comp (p.comp e.symm.toLinearMap)

/-- The transported map retains its original three applications; this prevents concrete sheaf expansion. -/
private theorem conjugateSemilinear_apply
    {R A : Type u} [CommRing R] [CommRing A] {α : R →+* A}
    {C M : Type*} [AddCommGroup C] [AddCommGroup M] [Module R C] [Module R M]
    {D N : Type*} [AddCommGroup D] [AddCommGroup N] [Module A D] [Module A N]
    (e : C ≃ₗ[R] M) (p : C →ₛₗ[α] D) (q : D ≃ₗ[A] N) (x : M) :
    conjugateSemilinear e p q x = q (p (e.symm x)) := rfl

end AlgebraEvaluation

section AffinePullback

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent MinimalScheme

variable {X Y : Scheme.{u}}

/-- Cancel a prescribed inverse-comparison equation in an arbitrary category before substituting sheaf data. -/
private theorem precompose_inverse_eq {C : Type*} [Category C] {P Q T : C}
    (e : P ≅ Q) (a : Q ⟶ T) (b : P ⟶ T) (h : a = e.inv ≫ b) : e.hom ≫ a = b := by
  rw [h, Iso.hom_inv_id_assoc]

/-- The existing tensor-Hom dual pairing evaluates actual local dual sections on actual local vectors. -/
private theorem dualPairing_pure_value (M : X.Modules) (U : X.Opensᵒᵖ)
    (a : (dualModule M).val.obj U) (m : M.val.obj U) :
    (moduleDualEvaluation M).val.app U (tensorModulePure (dualModule M) M U a m) =
      moduleHomEval M (unitModule X) U.unop a m := by
  change (tensorModuleHomEquiv (dualModule M) M (unitModule X)
    (moduleDualEvaluation M)).app U (a ⊗ₜ[X.presheaf.obj U] m) = _
  change ((tensorModuleHomEquiv (dualModule M) M (unitModule X))
    ((tensorModuleHomEquiv (dualModule M) M (unitModule X)).symm
      ((moduleHomPresheafHomEquiv M (unitModule X) (dualModule M)).symm
        (𝟙 (dualModule M).val)))).app U (a ⊗ₜ[X.presheaf.obj U] m) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Actual dual pullback pairs original affine sections by the original map of section rings. -/
theorem dualModulePullbackIso_affine_pairing (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) (a : (dualModule M).val.obj (op U.1))
    (m : M.val.obj (op U.1)) :
    (show Γ(Y, V.1) from moduleHomEval ((Scheme.Modules.pullback f).obj M) (unitModule Y) V.1
      ((dualModulePullbackIso f M hM).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (dualModule M) U V inside a))
      (affinePullbackSectionsMap f M U V inside m)) =
      (f.appLE U.1 V.1 inside).hom
        (show Γ(X, U.1) from moduleHomEval M (unitModule X) U.1 a m) := by
  let q := quasiCoherentPullbackTensorIso f
    (dualModule_isFiniteLocallyFree M hM).quasiCoherent hM.quasiCoherent
  have heq : pullbackTensorMap f (dualModule M) M ≫
      tensorModuleMap (dualModulePullbackIso f M hM).hom (𝟙 ((Scheme.Modules.pullback f).obj M)) ≫
        moduleDualEvaluation ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullback f).map (moduleDualEvaluation M) ≫
        (RealizationFamilies.unitModulePullbackIso f).hom :=
    precompose_inverse_eq q _ _ (dualModulePullbackIso_evaluation f M hM)
  have h := congrArg (fun k => k.val.app (op V.1)
    (affinePullbackSectionsMap f (tensorModule (dualModule M) M) U V inside
      (tensorModulePure (dualModule M) M (op U.1) a m))) heq
  change (moduleDualEvaluation ((Scheme.Modules.pullback f).obj M)).val.app (op V.1)
    ((tensorModuleMap (dualModulePullbackIso f M hM).hom (𝟙 _)).val.app (op V.1)
      ((pullbackTensorMap f (dualModule M) M).val.app (op V.1)
        (affinePullbackSectionsMap f (tensorModule (dualModule M) M) U V inside
          (tensorModulePure (dualModule M) M (op U.1) a m)))) =
    (RealizationFamilies.unitModulePullbackIso f).hom.val.app (op V.1)
      (((Scheme.Modules.pullback f).map (moduleDualEvaluation M)).val.app (op V.1)
        (affinePullbackSectionsMap f (tensorModule (dualModule M) M) U V inside
          (tensorModulePure (dualModule M) M (op U.1) a m))) at h
  rw [affinePullbackSectionsMap_tensor_pure, tensorModuleMap_pure, dualPairing_pure_value,
    affinePullbackSectionsMap_naturality, dualPairing_pure_value, affinePullbackSectionsMap_unit] at h
  exact h

/-- Read the native affine section pull as a semilinear map over its original appLE ring homomorphism. -/
private def affineSectionPullbackSemilinear (f : Y ⟶ X) (M : X.Modules)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    M.val.obj (op U.1) →ₛₗ[(f.appLE U.1 V.1 inside).hom]
      ((Scheme.Modules.pullback f).obj M).val.obj (op V.1) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Module Γ(X, U.1) (((Scheme.Modules.pullback f).obj M).val.obj (op V.1)) :=
    Module.compHom _ (f.appLE U.1 V.1 inside).hom
  exact
    { toFun := affinePullbackSectionsMap f M U V inside
      map_add' := (affinePullbackSectionsMap f M U V inside).map_add
      map_smul' := (affinePullbackSectionsMap f M U V inside).map_smul }

/-- An original affine basis gives the actual pulled-back basis on every related affine open. -/
def coefficientAffinePullbackBasis (f : Y ⟶ X) (M : X.Modules)
    (hM : IsQuasiCoherentModule M) (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (M.val.obj (op U.1))) :
    Module.Basis ι Γ(Y, V.1) (((Scheme.Modules.pullback f).obj M).val.obj (op V.1)) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  exact (b.baseChange Γ(Y, V.1)).map (affinePullbackSectionsEquiv f M hM U V inside)

/-- The pulled-back basis vector is the actual affine pullback of the original vector. -/
theorem coefficientAffinePullbackBasis_apply (f : Y ⟶ X) (M : X.Modules)
    (hM : IsQuasiCoherentModule M) (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (M.val.obj (op U.1))) (i : ι) :
    coefficientAffinePullbackBasis f M hM U V inside b i =
      affinePullbackSectionsMap f M U V inside (b i) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  change affinePullbackSectionsEquiv f M hM U V inside (b.baseChange Γ(Y, V.1) i) = _
  rw [Module.Basis.baseChange_apply, affinePullbackSectionsEquiv_unit]

/-- Pulling a vector and reading its coordinates applies precisely the actual section ring homomorphism. -/
theorem coefficientAffinePullbackBasis_unit (f : Y ⟶ X) (M : X.Modules)
    (hM : IsQuasiCoherentModule M) (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (M.val.obj (op U.1))) (m : M.val.obj (op U.1)) (i : ι) :
    (coefficientAffinePullbackBasis f M hM U V inside b).equivFun
      (affinePullbackSectionsMap f M U V inside m) i =
        (f.appLE U.1 V.1 inside).hom (b.equivFun m i) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  change (b.baseChange Γ(Y, V.1)).equivFun
    ((affinePullbackSectionsEquiv f M hM U V inside).symm
      (affinePullbackSectionsMap f M U V inside m)) i = _
  rw [← affinePullbackSectionsEquiv_unit f M hM U V inside m, LinearEquiv.symm_apply_apply]
  simp only [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]

/-- A pulled-back local dual acts on every target vector by its scalar-extended original basis values. -/
theorem dualModulePullbackIso_affine_form (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) {ι : Type u} [Fintype ι]
    (b : Module.Basis ι Γ(X, U.1) (M.val.obj (op U.1)))
    (a : (dualModule M).val.obj (op U.1))
    (m : ((Scheme.Modules.pullback f).obj M).val.obj (op V.1)) :
    dualAffineSectionsEquiv ((Scheme.Modules.pullback f).obj M) hM.pullback V
      ((dualModulePullbackIso f M hM).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (dualModule M) U V inside a)) m =
      ∑ i, (f.appLE U.1 V.1 inside).hom (dualAffineSectionsEquiv M hM U a (b i)) *
        (coefficientAffinePullbackBasis f M hM.quasiCoherent U V inside b).equivFun m i := by
  let β := coefficientAffinePullbackBasis f M hM.quasiCoherent U V inside b
  let φ := dualAffineSectionsEquiv ((Scheme.Modules.pullback f).obj M) hM.pullback V
    ((dualModulePullbackIso f M hM).hom.val.app (op V.1)
      (affinePullbackSectionsMap f (dualModule M) U V inside a))
  change φ m = _
  calc
    φ m = φ (∑ i, β.equivFun m i • β i) := congrArg φ (β.sum_equivFun m).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      have hp := dualModulePullbackIso_affine_pairing f M hM U V inside a (b i)
      change φ (affinePullbackSectionsMap f M U V inside (b i)) =
        (f.appLE U.1 V.1 inside).hom (dualAffineSectionsEquiv M hM U a (b i)) at hp
      change β.equivFun m i • φ (coefficientAffinePullbackBasis f M hM.quasiCoherent U V inside b i) = _
      rw [coefficientAffinePullbackBasis_apply, hp]
      exact mul_comm _ _

/-- Actual coefficient transport in the two intrinsic affine module presentations. -/
def coefficientAffineModuleTransport (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) (d : ℕ) :
    SymmetricCoefficientModule Γ(X, U.1) (E.val.obj (op U.1)) (F.val.obj (op U.1)) d →ₛₗ[
      (f.appLE U.1 V.1 inside).hom]
        SymmetricCoefficientModule Γ(Y, V.1) (((Scheme.Modules.pullback f).obj E).val.obj (op V.1))
          (((Scheme.Modules.pullback f).obj F).val.obj (op V.1)) d :=
  conjugateSemilinear (symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d)
    (((symmetricCoefficientPullbackIso f E F hE hF d).hom.val.app (op V.1)).hom.comp
      (affineSectionPullbackSemilinear f (symmetricCoefficientSheaf E F d) U V inside))
    (symmetricCoefficientSheaf_affineSectionEquiv ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback V d)

/-- The affine intrinsic transport is precisely the actual section pull and sheaf comparison. -/
theorem coefficientAffineModuleTransport_apply (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) (d : ℕ)
    (c : SymmetricCoefficientModule Γ(X, U.1) (E.val.obj (op U.1)) (F.val.obj (op U.1)) d) :
    coefficientAffineModuleTransport f E F hE hF U V inside d c =
      symmetricCoefficientSheaf_affineSectionEquiv ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback V d
          ((symmetricCoefficientPullbackIso f E F hE hF d).hom.val.app (op V.1)
            (affinePullbackSectionsMap f (symmetricCoefficientSheaf E F d) U V inside
              ((symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d).symm c))) := by
  exact conjugateSemilinear_apply _ _ _ c

/-- Every actual affine pure coefficient transports with the original output and actual dual base changes. -/
theorem coefficientAffineModuleTransport_pure (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) (d : ℕ)
    (i : Fin (d + 1)) (y : F.val.obj (op U.1))
    (a : ULift.{u} (Fin i.val) → Module.Dual Γ(X, U.1) (E.val.obj (op U.1))) :
    coefficientAffineModuleTransport f E F hE hF U V inside d
      (y ⊗ₜ[Γ(X, U.1)] DirectSum.lof Γ(X, U.1) (Fin (d + 1))
        (fun j => SymmetricDegree Γ(X, U.1) (Module.Dual Γ(X, U.1) (E.val.obj (op U.1))) j.val) i
          (SymmetricPower.tprod Γ(X, U.1) a)) =
      affinePullbackSectionsMap f F U V inside y ⊗ₜ[Γ(Y, V.1)]
        DirectSum.lof Γ(Y, V.1) (Fin (d + 1))
          (fun j => SymmetricDegree Γ(Y, V.1)
            (Module.Dual Γ(Y, V.1) (((Scheme.Modules.pullback f).obj E).val.obj (op V.1))) j.val) i
              (SymmetricPower.tprod Γ(Y, V.1) (fun k =>
                dualAffineSectionsEquiv ((Scheme.Modules.pullback f).obj E) hE.pullback V
                  ((dualModulePullbackIso f E hE).hom.val.app (op V.1)
                    (affinePullbackSectionsMap f (dualModule E) U V inside
                      ((dualAffineSectionsEquiv E hE U).symm (a k)))))) := by
  let eU := symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
  let aU := fun k => (dualAffineSectionsEquiv E hE U).symm (a k)
  have hp : eU.symm (y ⊗ₜ[Γ(X, U.1)] DirectSum.lof Γ(X, U.1) (Fin (d + 1))
      (fun j => SymmetricDegree Γ(X, U.1) (Module.Dual Γ(X, U.1) (E.val.obj (op U.1))) j.val) i
        (SymmetricPower.tprod Γ(X, U.1) a)) = symmetricCoefficientPure E F d i (op U.1) y aU := by
    apply eU.injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
      (symmetricCoefficientPure E F d i (op U.1) y aU)
    rw [symmetricCoefficientSheaf_affineSectionEquiv_pure]
    have ha : (fun k => dualAffineSectionsEquiv E hE U (aU k)) = a :=
      funext (fun k => (dualAffineSectionsEquiv E hE U).apply_symm_apply (a k))
    rw [ha]
  rw [coefficientAffineModuleTransport_apply, hp, symmetricCoefficientPullbackIso_affine_pure,
    symmetricCoefficientSheaf_affineSectionEquiv_pure]

/-- Every local coefficient, after arbitrary affine base change, evaluates by its original all-algebra natural map. -/
theorem coefficientEvaluationMap_affine_baseChange (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ)
    (x : unitModule Y ⟶ (Scheme.Modules.pullback f).obj E)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    (coefficientAffinePullbackBasis f F hF.quasiCoherent U V inside bF).equivFun
      ((coefficientEvaluationMap ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) d x).val.app (op V.1)
          ((symmetricCoefficientPullbackIso f E F hE hF d).hom.val.app (op V.1)
            (affinePullbackSectionsMap f (symmetricCoefficientSheaf E F d) U V inside c))) =
      (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c).val.app Γ(Y, V.1)
        ((coefficientAffinePullbackBasis f E hE.quasiCoherent U V inside bE).equivFun
          (x.val.app (op V.1) (1 : Γ(Y, V.1)))) := by
  let R := Γ(X, U.1)
  let A := Γ(Y, V.1)
  let α : R →+* A := (f.appLE U.1 V.1 inside).hom
  letI : Algebra R A := α.toAlgebra
  letI := Fintype.ofFinite ι
  let βE := coefficientAffinePullbackBasis f E hE.quasiCoherent U V inside bE
  let βF := coefficientAffinePullbackBasis f F hF.quasiCoherent U V inside bF
  let eU := symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
  let m := x.val.app (op V.1) (1 : A)
  let tr := coefficientAffineModuleTransport f E F hE hF U V inside d
  let Q := βF.equivFun.toLinearMap.comp (symmetricCoefficientBasisEvaluation βE βF d m)
  let L := Q.comp tr
  let K := symmetricCoefficientBasisAlgebraEvaluation bE bF d α (βE.equivFun m)
  have hL (t : SymmetricCoefficientModule R (E.val.obj (op U.1)) (F.val.obj (op U.1)) d) :
      L t = Q (tr t) := LinearMap.comp_apply Q tr t
  have hQ (t : SymmetricCoefficientModule A (((Scheme.Modules.pullback f).obj E).val.obj (op V.1))
      (((Scheme.Modules.pullback f).obj F).val.obj (op V.1)) d) :
      Q t = βF.equivFun (symmetricCoefficientBasisEvaluation βE βF d m t) :=
    LinearMap.comp_apply _ _ t
  have h : L = K := by
    apply coefficientSemilinearMap_ext α
    intro y i a
    let aU := fun k => (dualAffineSectionsEquiv E hE U).symm (a k)
    rw [hL, coefficientAffineModuleTransport_pure, hQ,
      symmetricCoefficientBasisEvaluation_generator, map_smul]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [symmetricCoefficientBasisAlgebraEvaluation_generator,
      coefficientAffinePullbackBasis_unit]
    have hv : ∀ k, dualAffineSectionsEquiv ((Scheme.Modules.pullback f).obj E) hE.pullback V
        ((dualModulePullbackIso f E hE).hom.val.app (op V.1)
          (affinePullbackSectionsMap f (dualModule E) U V inside (aU k))) m =
        ∑ l, α (a k (bE l)) * βE.equivFun m l := by
      intro k
      rw [dualModulePullbackIso_affine_form f E hE U V inside bE (aU k) m]
      simp only [aU, LinearEquiv.apply_symm_apply]
      rfl
    have hp : (∏ k, dualAffineSectionsEquiv ((Scheme.Modules.pullback f).obj E) hE.pullback V
        ((dualModulePullbackIso f E hE).hom.val.app (op V.1)
          (affinePullbackSectionsMap f (dualModule E) U V inside
            ((dualAffineSectionsEquiv E hE U).symm (a k)))) m) =
        ∏ k, ∑ l, α (a k (bE l)) * βE.equivFun m l :=
      Finset.prod_congr rfl (fun k _ => hv k)
    exact (congrArg (fun z : A => z * α (bF.equivFun y j)) hp).trans (mul_comm _ _)
  rw [coefficientEvaluationMap_affine ((Scheme.Modules.pullback f).obj E)
    ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback V βE βF]
  have hc := DFunLike.congr_fun h (eU c)
  rw [hL, coefficientAffineModuleTransport_apply, LinearEquiv.symm_apply_apply] at hc
  rw [symmetricCoefficientBasisAlgebraEvaluation_natural] at hc
  exact hc

end AffinePullback

section AffineTests

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent MinimalScheme

variable {X : Scheme.{u}}

/-- A local coefficient on any source affine chart gives its actual coefficient point on every affine test above it. -/
def coefficientAffineTestPoint (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U : X.affineOpens)
    (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    unitModule T ⟶ symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
      ((Scheme.Modules.pullback g).obj F) d :=
  (symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
    ((Scheme.Modules.pullback g).obj F) d).unitHomEquiv.symm
      ((moduleSectionsTopEquiv (symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
        ((Scheme.Modules.pullback g).obj F) d)).symm
          ((symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤)
            (affinePullbackSectionsMap g (symmetricCoefficientSheaf E F d) U
              ⟨⊤, isAffineOpen_top T⟩ inside c)))

/-- Reading the native coefficient point at the top gives exactly the original affine pullback section. -/
theorem coefficientAffineTestPoint_top (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U : X.affineOpens)
    (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    moduleSectionsTopEquiv (symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
      ((Scheme.Modules.pullback g).obj F) d)
      ((symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
        ((Scheme.Modules.pullback g).obj F) d).unitHomEquiv
          (coefficientAffineTestPoint E F hE hF d T g U inside c)) =
      (symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤)
        (affinePullbackSectionsMap g (symmetricCoefficientSheaf E F d) U
          ⟨⊤, isAffineOpen_top T⟩ inside c) := by
  rw [coefficientAffineTestPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The coefficient point's actual structure-module map evaluates one to that same native top section. -/
theorem coefficientAffineTestPoint_apply_one (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U : X.affineOpens)
    (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    (coefficientAffineTestPoint E F hE hF d T g U inside c).val.app (op ⊤) (1 : Γ(T, ⊤)) =
      (symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤)
        (affinePullbackSectionsMap g (symmetricCoefficientSheaf E F d) U
          ⟨⊤, isAffineOpen_top T⟩ inside c) := by
  have h := coefficientAffineTestPoint_top E F hE hF d T g U inside c
  change ((symmetricCoefficientSheaf ((Scheme.Modules.pullback g).obj E)
    ((Scheme.Modules.pullback g).obj F) d).unitHomEquiv
      (coefficientAffineTestPoint E F hE hF d T g U inside c)).val (op ⊤) = _ at h
  exact (SheafOfModules.unitHomEquiv_apply_coe _
    (coefficientAffineTestPoint E F hE hF d T g U inside c) (op ⊤)).symm.trans h

/-- Evaluate a local actual coefficient on an arbitrary actual affine test point, without a presentation field. -/
def coefficientAffineTestEvaluate (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U : X.affineOpens)
    (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) (x : ModulePoint E g) : ModulePoint F g :=
  coefficientEvaluateAtPoint ((Scheme.Modules.pullback g).obj E) ((Scheme.Modules.pullback g).obj F) d
    (coefficientAffineTestPoint E F hE hF d T g U inside c) x

/-- The actual affine test evaluation reads the native coefficient section through the original evaluation map. -/
theorem coefficientAffineTestEvaluate_top (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (T : Scheme.{u}) [IsAffine T] (g : T ⟶ X) (U : X.affineOpens)
    (inside : (⊤ : T.Opens) ≤ g ⁻¹ᵁ U.1)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) (x : ModulePoint E g) :
    modulePointTopEquiv F g (coefficientAffineTestEvaluate E F hE hF d T g U inside c x) =
      (coefficientEvaluationMap ((Scheme.Modules.pullback g).obj E) ((Scheme.Modules.pullback g).obj F) d x).val.app (op ⊤)
          ((symmetricCoefficientPullbackIso g E F hE hF d).hom.val.app (op ⊤)
            (affinePullbackSectionsMap g (symmetricCoefficientSheaf E F d) U
              ⟨⊤, isAffineOpen_top T⟩ inside c)) := by
  rw [modulePointTopEquiv_apply]
  change (coefficientEvaluationMap ((Scheme.Modules.pullback g).obj E) ((Scheme.Modules.pullback g).obj F) d x).val.app (op ⊤)
      ((coefficientAffineTestPoint E F hE hF d T g U inside c).val.app (op ⊤) (1 : Γ(T, ⊤))) = _
  rw [coefficientAffineTestPoint_apply_one]

end AffineTests
section AlgebraTests

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent MinimalScheme
open ConstrainedChanges.PolynomialNaturalMaps
open scoped Classical TensorProduct

variable {X : Scheme.{u}}

/-- Every original affine algebra test maps its top open inside the original affine chart. -/
theorem coefficientAffineAlgebraTest_inside (U : X.affineOpens)
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] :
    (⊤ : (Spec (.of S)).Opens) ≤ sheafAffineAlgebraTest U S ⁻¹ᵁ U.1 := by
  simp only [sheafAffineAlgebraTest, Scheme.Hom.comp_preimage,
    U.property.fromSpec_preimage_self, Scheme.Hom.preimage_top, le_refl]

/-- The canonical affine chart reads its own coefficient ring through the existing ΓSpec scalar isomorphism. -/
private theorem fromSpec_affineScalar (U : X.affineOpens)
    (inside : (⊤ : (Spec Γ(X, U.1)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.1) :
    U.property.fromSpec.appLE U.1 ⊤ inside = (Scheme.ΓSpecIso Γ(X, U.1)).inv := by
  change U.property.fromSpec.app U.1 ≫
    (Spec Γ(X, U.1)).presheaf.map (homOfLE inside).op = _
  rw [U.property.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have hi : (eqToHom U.property.fromSpec_preimage_self).op ≫ (homOfLE inside).op = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [hi, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The canonical spectrum scalar isomorphism cancels on actual ring elements. -/
private theorem spectrumScalar_hom_inv (S : Type u) [CommRing S] (s : S) :
    (Scheme.ΓSpecIso (.of S)).hom ((Scheme.ΓSpecIso (.of S)).inv s) = s :=
  congrArg (fun k : CommRingCat.of S ⟶ CommRingCat.of S => k s)
    (Scheme.ΓSpecIso (.of S)).inv_hom_id

/-- The actual test's affine section map becomes the supplied coefficient homomorphism under ΓSpecIso. -/
theorem coefficientAffineAlgebraTest_scalar (U : X.affineOpens)
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (r : Γ(X, U.1)) :
    (Scheme.ΓSpecIso (.of S)).hom
      (((sheafAffineAlgebraTest U S).appLE U.1 ⊤
        (coefficientAffineAlgebraTest_inside U S)).hom r) = algebraMap Γ(X, U.1) S r := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) S))
  have hU : (⊤ : (Spec Γ(X, U.1)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.1 := by
    rw [U.property.fromSpec_preimage_self]
  have hV : (⊤ : (Spec (.of S)).Opens) ≤ f ⁻¹ᵁ ⊤ := by simp
  have hc := Scheme.Hom.appLE_comp_appLE f U.property.fromSpec U.1 ⊤ ⊤ hU hV
  have heq : (sheafAffineAlgebraTest U S).appLE U.1 ⊤
      (coefficientAffineAlgebraTest_inside U S) =
      (Scheme.ΓSpecIso Γ(X, U.1)).inv ≫ f.appTop := by
    calc
      _ = U.property.fromSpec.appLE U.1 ⊤ hU ≫ f.appLE ⊤ ⊤ hV := hc.symm
      _ = _ := by
        rw [fromSpec_affineScalar, show f.appLE ⊤ ⊤ hV = f.appTop from
          (Scheme.Hom.app_eq_appLE f (U := ⊤)).symm]
  have h := congrArg (fun k => k r) heq
  have hn := congrArg (fun k => k r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap Γ(X, U.1) S)))
  have hr : ((sheafAffineAlgebraTest U S).appLE U.1 ⊤
      (coefficientAffineAlgebraTest_inside U S)).hom r =
      (Scheme.ΓSpecIso (.of S)).inv (algebraMap Γ(X, U.1) S r) := h.trans hn.symm
  exact (congrArg (Scheme.ΓSpecIso (.of S)).hom hr).trans (spectrumScalar_hom_inv S _)

/-- Expose the existing all-algebra point equivalence using the actual pulled affine basis. -/
private theorem algebraPoint_coordinateReadout (M : X.Modules) (qc : IsQuasiCoherentModule M)
    (U : X.affineOpens) {ι : Type u} [Finite ι]
    (b : Module.Basis ι Γ(X, U.1) (M.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S]
    (x : ModulePoint M (sheafAffineAlgebraTest U S)) :
    sheafAffineAlgebraPointEquiv M qc U b S x =
      fun i => (Scheme.ΓSpecIso (.of S)).hom
        ((coefficientAffinePullbackBasis (sheafAffineAlgebraTest U S) M qc U
          ⟨⊤, isAffineOpen_top _⟩ (coefficientAffineAlgebraTest_inside U S) b).equivFun
            (modulePointTopEquiv M (sheafAffineAlgebraTest U S) x) i) := rfl

/-- The established actual point basis expansion recovers its supplied coordinates under ΓSpecIso. -/
private theorem algebraPoint_inputCoordinates (M : X.Modules) (qc : IsQuasiCoherentModule M)
    (U : X.affineOpens) {ι : Type u} [Fintype ι]
    (b : Module.Basis ι Γ(X, U.1) (M.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] (v : ι → S) :
    (coefficientAffinePullbackBasis (sheafAffineAlgebraTest U S) M qc U
      ⟨⊤, isAffineOpen_top _⟩ (coefficientAffineAlgebraTest_inside U S) b).equivFun
        (modulePointTopEquiv M (sheafAffineAlgebraTest U S)
          ((sheafAffineAlgebraPointEquiv M qc U b S).symm v)) =
      fun i => (Scheme.ΓSpecIso (.of S)).inv (v i) := by
  rw [sheafAffineAlgebraPointEquiv_symm_top]
  let β := coefficientAffinePullbackBasis (sheafAffineAlgebraTest U S) M qc U
    ⟨⊤, isAffineOpen_top _⟩ (coefficientAffineAlgebraTest_inside U S) b
  have hb : ∀ i, affinePullbackSectionsMap (sheafAffineAlgebraTest U S) M U
      ⟨⊤, isAffineOpen_top _⟩ (coefficientAffineAlgebraTest_inside U S) (b i) = β i :=
    fun i => (coefficientAffinePullbackBasis_apply (sheafAffineAlgebraTest U S) M qc U
      ⟨⊤, isAffineOpen_top _⟩ (coefficientAffineAlgebraTest_inside U S) b i).symm
  simp_rw [hb]
  change β.equivFun (∑ i, (show Γ(Spec (.of S), ⊤) from (Scheme.ΓSpecIso (.of S)).inv (v i)) • β i) = _
  rw [← Module.Basis.equivFun_symm_apply β
    (fun i => (show Γ(Spec (.of S), ⊤) from (Scheme.ΓSpecIso (.of S)).inv (v i))),
    LinearEquiv.apply_symm_apply]

/-- All coefficient algebras read actual local-coefficient evaluation as the existing independent natural map. -/
theorem coefficientAffineTestEvaluate_freeChart (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ)
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S]
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) (v : ι → S) :
    sheafAffineAlgebraPointEquiv F hF.quasiCoherent U bF S
      (coefficientAffineTestEvaluate E F hE hF d (Spec (.of S)) (sheafAffineAlgebraTest U S) U
        (coefficientAffineAlgebraTest_inside U S) c
          ((sheafAffineAlgebraPointEquiv E hE.quasiCoherent U bE S).symm v)) =
      (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c).val.app S v := by
  letI := Fintype.ofFinite ι
  let g := sheafAffineAlgebraTest U S
  let V : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let inside := coefficientAffineAlgebraTest_inside U S
  let A := Γ(Spec (.of S), ⊤)
  let α : Γ(X, U.1) →+* A := (g.appLE U.1 ⊤ inside).hom
  letI : Algebra Γ(X, U.1) A := α.toAlgebra
  let βE := coefficientAffinePullbackBasis g E hE.quasiCoherent U V inside bE
  let βF := coefficientAffinePullbackBasis g F hF.quasiCoherent U V inside bF
  let P := (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c).val
  let x := (sheafAffineAlgebraPointEquiv E hE.quasiCoherent U bE S).symm v
  let γ : A →ₐ[Γ(X, U.1)] S :=
    { toRingHom := (Scheme.ΓSpecIso (.of S)).hom.hom
      commutes' := fun r => coefficientAffineAlgebraTest_scalar U S r }
  rw [algebraPoint_coordinateReadout]
  funext j
  change (Scheme.ΓSpecIso (.of S)).hom
    (βF.equivFun (modulePointTopEquiv F g
      (coefficientAffineTestEvaluate E F hE hF d (Spec (.of S)) g U inside c x)) j) = P.app S v j
  rw [coefficientAffineTestEvaluate_top]
  have hb := coefficientEvaluationMap_affine_baseChange g E F hE hF U V inside bE bF d x c
  rw [congrFun hb j]
  rw [← modulePointTopEquiv_apply E g x]
  rw [algebraPoint_inputCoordinates]
  have hn := P.naturality γ (fun i => (Scheme.ΓSpecIso (.of S)).inv (v i)) j
  have hγ : γ ∘ (fun i => (Scheme.ΓSpecIso (.of S)).inv (v i)) = v :=
    funext (fun i => spectrumScalar_hom_inv S (v i))
  change γ (P.app A (fun i => (Scheme.ΓSpecIso (.of S)).inv (v i)) j) = P.app S v j
  exact hn.trans (congrArg (fun t : ι → S => P.app S t j) hγ)

/-- The generic polynomial algebra gives formal polynomial readout of the actual evaluation, coefficient by coefficient. -/
theorem coefficientAffineTestEvaluate_generic (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (U : X.affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op U.1)) :
    sheafAffineAlgebraPointEquiv F hF.quasiCoherent U bF (MvPolynomial ι Γ(X, U.1))
      (coefficientAffineTestEvaluate E F hE hF d (Spec (.of (MvPolynomial ι Γ(X, U.1))))
        (sheafAffineAlgebraTest U (MvPolynomial ι Γ(X, U.1))) U
          (coefficientAffineAlgebraTest_inside U (MvPolynomial ι Γ(X, U.1))) c
            ((sheafAffineAlgebraPointEquiv E hE.quasiCoherent U bE (MvPolynomial ι Γ(X, U.1))).symm
              MvPolynomial.X)) =
      extract (symmetricCoefficientSheaf_freeChartNaturalEquiv E F hE hF U bE bF d c).val :=
  coefficientAffineTestEvaluate_freeChart E F hE hF U bE bF d (MvPolynomial ι Γ(X, U.1)) c MvPolynomial.X

end AlgebraTests
end SHIGURE.PolynomialRealizations
