import Formal.SHIGURE.Part2.AffineBaseChange
import Mathlib.RingTheory.Localization.BaseChange

/-! # Localization of the symmetric algebra

This is the ring-theoretic localization input to the quasi-coherence assertion
in Theorem 6.10. There are no finiteness, freeness, or flatness hypotheses.

## Implementation notes

The canonical map is the composite of the unit-tensor inclusion and the
existing `baseChangeSymmetric` equivalence. Its algebra structure is explicitly
that composite, so the localization assertion concerns the canonical map.
The proof transports mathlib's tensor-product localization instance along
that equivalence; it does not reconstruct the symmetric algebra comparison.
-/

open scoped TensorProduct

noncomputable section

namespace SHIGURE

variable {R : Type*} [CommRing R]
variable (A : Type*) [CommRing A] [Algebra R A]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The canonical coefficient-extension map used for Theorem 6.10.
It sends each generator to its unit tensor. -/
def symmetricLocalizationMap :
    SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra A (A ⊗[R] M) :=
  ((baseChangeSymmetric A M).toAlgHom.restrictScalars R).comp
    Algebra.TensorProduct.includeRight

/-- Generator computation for the canonical localization map.
The normal form is the generator of the unit tensor. -/
@[simp]
theorem symmetricLocalizationMap_ι (m : M) :
    symmetricLocalizationMap A M (SymmetricAlgebra.ι R M m) =
      SymmetricAlgebra.ι A (A ⊗[R] M) ((1 : A) ⊗ₜ[R] m) :=
  baseChangeSymmetric_tmul_ι A M 1 m

/-- The canonical map takes a scalar to its image in the localized
coefficient ring, followed by the symmetric-algebra structure map. -/
theorem symmetricLocalizationMap_algebraMap (r : R) :
    symmetricLocalizationMap A M (algebraMap R (SymmetricAlgebra R M) r) =
      algebraMap A (SymmetricAlgebra A (A ⊗[R] M)) (algebraMap R A r) :=
  (symmetricLocalizationMap A M).commutes r

/-- Naturality of localization in the module of generators, used when
comparing localized module presentations in Theorem 6.10. -/
theorem symmetricLocalizationMap_natural
    {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (symmetricLocalizationMap A N).comp (symmetricMap M f) =
      ((symmetricMap (A ⊗[R] M) (f.baseChange A)).restrictScalars R).comp
        (symmetricLocalizationMap A M) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro m
  change symmetricLocalizationMap A N (symmetricMap M f (SymmetricAlgebra.ι R M m)) =
    symmetricMap (A ⊗[R] M) (f.baseChange A)
      (symmetricLocalizationMap A M (SymmetricAlgebra.ι R M m))
  simp only [symmetricMap_ι, symmetricLocalizationMap_ι, LinearMap.baseChange_tmul]


/-- The algebra structure for localization is induced by the canonical map,
rather than supplied as independent data. -/
def symmetricLocalizationAlgebra :
    Algebra (SymmetricAlgebra R M) (SymmetricAlgebra A (A ⊗[R] M)) :=
  (symmetricLocalizationMap A M).toRingHom.toAlgebra

/-- The structure map of `symmetricLocalizationAlgebra` is the specified
coefficient-extension map. -/
theorem symmetricLocalizationAlgebra_algebraMap :
    letI := symmetricLocalizationAlgebra (R := R) A M
    algebraMap (SymmetricAlgebra R M) (SymmetricAlgebra A (A ⊗[R] M)) =
      (symmetricLocalizationMap A M).toRingHom :=
  rfl

/-- The unit tensor computes the canonical symmetric-algebra map. -/
theorem baseChangeSymmetric_one_tmul (p : SymmetricAlgebra R M) :
    baseChangeSymmetric A M ((1 : A) ⊗ₜ[R] p) = symmetricLocalizationMap A M p :=
  rfl

/-- The inverse coefficient-extension comparison takes a generator of
a pure tensor back to the matching tensor of an original generator. -/
theorem baseChangeSymmetric_symm_ι_tmul (a : A) (m : M) :
    (baseChangeSymmetric A M).symm
        (SymmetricAlgebra.ι A (A ⊗[R] M) (a ⊗ₜ[R] m)) =
      a ⊗ₜ[R] SymmetricAlgebra.ι R M m := by
  apply (baseChangeSymmetric A M).injective
  rw [AlgEquiv.apply_symm_apply, baseChangeSymmetric_tmul_ι]

/-- The existing base-change comparison, now over the original symmetric
algebra equipped with its canonical coefficient-extension map. -/
def symmetricLocalizationEquiv :
    letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A)
      (B := SymmetricAlgebra R M)
    letI := symmetricLocalizationAlgebra (R := R) A M
    (A ⊗[R] SymmetricAlgebra R M) ≃ₐ[SymmetricAlgebra R M]
      SymmetricAlgebra A (A ⊗[R] M) := by
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A)
    (B := SymmetricAlgebra R M)
  letI := symmetricLocalizationAlgebra (R := R) A M
  exact { (baseChangeSymmetric A M).toRingEquiv with commutes' := fun _ => rfl }

/-- The symmetric algebra of a localized module is the localization of the
original symmetric algebra at the scalar images. This supports the affine
localization test for quasi-coherence in Theorem 6.10. -/
theorem isLocalization_symmetricAlgebra (S : Submonoid R) [IsLocalization S A] :
    letI := symmetricLocalizationAlgebra (R := R) A M
    IsLocalization (Algebra.algebraMapSubmonoid (SymmetricAlgebra R M) S)
      (SymmetricAlgebra A (A ⊗[R] M)) := by
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A)
    (B := SymmetricAlgebra R M)
  letI := symmetricLocalizationAlgebra (R := R) A M
  exact IsLocalization.isLocalization_of_algEquiv _ (symmetricLocalizationEquiv A M)

/-- The symmetric algebra transports linear equivalences of generators.
This API is used to change the model of a localized module. -/
def symmetricMapEquiv {K : Type*} [CommRing K]
    {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (e : U ≃ₗ[K] V) :
    SymmetricAlgebra K U ≃ₐ[K] SymmetricAlgebra K V :=
  AlgEquiv.ofAlgHom (symmetricMap U e.toLinearMap) (symmetricMap V e.symm.toLinearMap)
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro v
      change symmetricMap U e.toLinearMap
        (symmetricMap V e.symm.toLinearMap (SymmetricAlgebra.ι K V v)) =
          SymmetricAlgebra.ι K V v
      simp only [symmetricMap_ι, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro u
      change symmetricMap V e.symm.toLinearMap
        (symmetricMap U e.toLinearMap (SymmetricAlgebra.ι K U u)) =
          SymmetricAlgebra.ι K U u
      simp only [symmetricMap_ι, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])

/-- A change of localized module model commutes with the generator map.
The normal form is the generator of the image under the linear equivalence. -/
@[simp]
theorem symmetricMapEquiv_ι {K : Type*} [CommRing K]
    {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (e : U ≃ₗ[K] V) (u : U) :
    symmetricMapEquiv e (SymmetricAlgebra.ι K U u) = SymmetricAlgebra.ι K V (e u) :=
  symmetricMap_ι U e.toLinearMap u

variable {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- The symmetric-algebra map attached to a localized-module structure map.
Its generators are exactly the given module map, with no chosen tensor model. -/
def symmetricLocalizedModuleMap (f : M →ₗ[R] N) :
    SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra A N :=
  SymmetricAlgebra.lift (((SymmetricAlgebra.ι A N).restrictScalars R).comp f)

/-- Generator formula for the symmetric-algebra map of a localized module.
The normal form is the image generator under the given module map. -/
@[simp]
theorem symmetricLocalizedModuleMap_ι (f : M →ₗ[R] N) (m : M) :
    symmetricLocalizedModuleMap A M f (SymmetricAlgebra.ι R M m) =
      SymmetricAlgebra.ι A N (f m) :=
  SymmetricAlgebra.lift_ι_apply _ m

/-- The algebra over the original symmetric algebra is fixed by the given
localized-module map. It is not an independent premise of localization. -/
def symmetricLocalizedModuleAlgebra (f : M →ₗ[R] N) :
    Algebra (SymmetricAlgebra R M) (SymmetricAlgebra A N) :=
  (symmetricLocalizedModuleMap A M f).toRingHom.toAlgebra

/-- The tensor model of a module localization induces the comparison of
symmetric algebras used in the affine quasi-coherence test in Theorem 6.10. -/
def symmetricLocalizedModuleEquiv (S : Submonoid R) [IsLocalization S A]
    (f : M →ₗ[R] N) [IsLocalizedModule S f] :
    (A ⊗[R] SymmetricAlgebra R M) ≃ₐ[A] SymmetricAlgebra A N :=
  (baseChangeSymmetric A M).trans
    (symmetricMapEquiv (IsLocalizedModule.isBaseChange S A f).equiv)

/-- The localized-module comparison commutes with the specified structure
map on the whole symmetric algebra, not only on its generators. -/
theorem symmetricLocalizedModuleEquiv_one_tmul (S : Submonoid R) [IsLocalization S A]
    (f : M →ₗ[R] N) [IsLocalizedModule S f] (p : SymmetricAlgebra R M) :
    symmetricLocalizedModuleEquiv A M S f ((1 : A) ⊗ₜ[R] p) =
      symmetricLocalizedModuleMap A M f p := by
  have h : ((symmetricLocalizedModuleEquiv A M S f).toAlgHom.restrictScalars R).comp
      Algebra.TensorProduct.includeRight = symmetricLocalizedModuleMap A M f := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m
    change symmetricMapEquiv (IsLocalizedModule.isBaseChange S A f).equiv
      (baseChangeSymmetric A M ((1 : A) ⊗ₜ[R] SymmetricAlgebra.ι R M m)) =
        symmetricLocalizedModuleMap A M f (SymmetricAlgebra.ι R M m)
    rw [baseChangeSymmetric_tmul_ι, symmetricMapEquiv_ι,
      IsBaseChange.equiv_tmul, one_smul, symmetricLocalizedModuleMap_ι]
  exact DFunLike.congr_fun h p

/-- For every localized module, its actual symmetric algebra is localized
at the scalar images along the map induced by the given module map.
All localization hypotheses come from the coefficient and module maps. -/
theorem isLocalization_symmetricAlgebra_of_isLocalizedModule
    (S : Submonoid R) [IsLocalization S A]
    (f : M →ₗ[R] N) [IsLocalizedModule S f] :
    letI := symmetricLocalizedModuleAlgebra A M f
    IsLocalization (Algebra.algebraMapSubmonoid (SymmetricAlgebra R M) S)
      (SymmetricAlgebra A N) := by
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A)
    (B := SymmetricAlgebra R M)
  letI := symmetricLocalizedModuleAlgebra A M f
  let e : (A ⊗[R] SymmetricAlgebra R M) ≃ₐ[SymmetricAlgebra R M]
      SymmetricAlgebra A N :=
    { (symmetricLocalizedModuleEquiv A M S f).toRingEquiv with
      commutes' := symmetricLocalizedModuleEquiv_one_tmul A M S f }
  exact IsLocalization.isLocalization_of_algEquiv _ e

end SHIGURE
