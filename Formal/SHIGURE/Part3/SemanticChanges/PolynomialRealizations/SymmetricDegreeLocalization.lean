import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeBaseChange
import Formal.SHIGURE.Part2.StackQuantities.SymmetricLocalization

/-! # Localization of actual symmetric degrees

The structure map is the restriction of the existing symmetric-algebra
map to its intrinsic degree submodule. Localization is proved by the
actual tensor comparison; no localization conclusion is an input field.
-/

universe u v w z
noncomputable section
open scoped TensorProduct

namespace SHIGURE.PolynomialRealizations

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Use the algebra map to view the target symmetric degree over the source ring before localizing
in Proposition 7.9(3). -/
local instance localizedSymmetricModule (n : ℕ) : Module R (SymmetricDegree A N n) :=
  Module.compHom _ (algebraMap R A)

/-- The restricted scalar action gives the tower needed to apply a module map to every tensor factor
in Proposition 7.9(3). -/
local instance localizedSymmetricTower (n : ℕ) : IsScalarTower R A (SymmetricDegree A N n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- Apply the given coefficient-semilinear module map to every tensor factor. -/
def symDegreeLocalizedModuleMap (f : M →ₗ[R] N) (n : ℕ) :
    SymmetricDegree R M n →ₗ[R] SymmetricDegree A N n :=
  symPowerLift (((SymmetricPower.tprod A).restrictScalars R).compLinearMap
    (fun _ : ULift.{u} (Fin n) => f))
    (fun e x => SymmetricPower.tprod_equiv e (fun i => f (x i)))

/-- B.4 localization API on the original quotient tensors. The normalization sends a pure
tensor to the tuple of its localized generators.
-/
@[simp] theorem symDegreeLocalizedModuleMap_tprod (f : M →ₗ[R] N) (n : ℕ)
    (x : ULift.{u} (Fin n) → M) :
    symDegreeLocalizedModuleMap (A := A) f n (SymmetricPower.tprod R x) =
      SymmetricPower.tprod A (fun i => f (x i)) :=
  symPowerLift_tprod _ _ x

/-- The actual tensor map commutes with the existing whole-algebra map. -/
theorem symDegreeLocalizedModuleMap_product (f : M →ₗ[R] N) (n : ℕ) :
    ((symPowerToAlgebra A N n).restrictScalars R).comp (symDegreeLocalizedModuleMap f n) =
      (SHIGURE.symmetricLocalizedModuleMap A M f).toLinearMap.comp (symPowerToAlgebra R M n) := by
  apply symPowerLinearMap_ext
  intro x
  change symPowerToAlgebra A N n
      (symDegreeLocalizedModuleMap f n (SymmetricPower.tprod R x)) =
    SHIGURE.symmetricLocalizedModuleMap A M f
      (symPowerToAlgebra R M n (SymmetricPower.tprod R x))
  rw [symDegreeLocalizedModuleMap_tprod, symPowerToAlgebra_tprod, symPowerToAlgebra_tprod]
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ =>
    (SHIGURE.symmetricLocalizedModuleMap_ι A M f (x i)).symm)

/-- Coefficient-semilinear maps preserve the actual intrinsic degree piece. -/
theorem symmetricLocalizedModuleMap_mem_degreePiece (f : M →ₗ[R] N) (n : ℕ)
    {x : SymmetricAlgebra R M} (hx : x ∈ intrinsicDegreePiece R M n) :
    SHIGURE.symmetricLocalizedModuleMap A M f x ∈ intrinsicDegreePiece A N n := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨symDegreeLocalizedModuleMap f n t, ?_⟩
  exact LinearMap.congr_fun (symDegreeLocalizedModuleMap_product f n) t

/-- The canonical degree restriction of the given semilinear module map. -/
def degreePieceLocalizedModuleMap (f : M →ₗ[R] N) (n : ℕ) :
    intrinsicDegreePiece R M n →ₗ[R] intrinsicDegreePiece A N n :=
  LinearMap.codRestrict ((intrinsicDegreePiece A N n).restrictScalars R)
    ((SHIGURE.symmetricLocalizedModuleMap A M f).toLinearMap.comp
      (intrinsicDegreePiece R M n).subtype)
    (fun x => symmetricLocalizedModuleMap_mem_degreePiece f n x.property)

/-- B.4 comparison with the actual symmetric algebra after localization. Its underlying
value is the canonical semilinear algebra map.
-/
@[simp] theorem degreePieceLocalizedModuleMap_coe (f : M →ₗ[R] N) (n : ℕ)
    (x : intrinsicDegreePiece R M n) :
    (degreePieceLocalizedModuleMap (A := A) f n x : SymmetricAlgebra A N) =
      SHIGURE.symmetricLocalizedModuleMap A M f x := rfl

/-- The restriction has the scalar law along the original coefficient map. -/
theorem degreePieceLocalizedModuleMap_smul (f : M →ₗ[R] N) (n : ℕ)
    (r : R) (x : intrinsicDegreePiece R M n) :
    degreePieceLocalizedModuleMap (A := A) f n (r • x) =
      algebraMap R A r • degreePieceLocalizedModuleMap f n x := by
  rw [map_smul, IsScalarTower.algebraMap_smul]

/-- Actual pure products retain the given map on every original factor. -/
theorem degreePieceLocalizedModuleMap_tprod (f : M →ₗ[R] N) (n : ℕ)
    (x : ULift.{u} (Fin n) → M) :
    (degreePieceLocalizedModuleMap (A := A) f n
      (symPowerToDegreePiece n (SymmetricPower.tprod R x)) : SymmetricAlgebra A N) =
      ∏ i, SymmetricAlgebra.ι A N (f (x i)) := by
  rw [degreePieceLocalizedModuleMap_coe, symPowerToDegreePiece_coe,
    symPowerToAlgebra_tprod, map_prod]
  exact Finset.prod_congr rfl (fun i _ => SHIGURE.symmetricLocalizedModuleMap_ι A M f (x i))

section Congr

variable {K : Type u} [CommRing K]
  {U : Type v} [AddCommGroup U] [Module K U]
  {V : Type z} [AddCommGroup V] [Module K V]

/-- An actual equivalence of generators restricts to an equivalence of degree submodules. -/
def degreePieceCongr (e : U ≃ₗ[K] V) (n : ℕ) :
    intrinsicDegreePiece K U n ≃ₗ[K] intrinsicDegreePiece K V n :=
  LinearEquiv.ofLinear (degreePieceMap e.toLinearMap n) (degreePieceMap e.symm.toLinearMap n)
    (by
      rw [← degreePieceMap_comp]
      have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext x
        exact e.apply_symm_apply x
      rw [he, degreePieceMap_id])
    (by
      rw [← degreePieceMap_comp]
      have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext x
        exact e.symm_apply_apply x
      rw [he, degreePieceMap_id])

/-- The homogeneous inclusion respects an actual module isomorphism. This readout connects
the intrinsic degree to the symmetric-algebra functor.
-/
@[simp] theorem degreePieceCongr_coe (e : U ≃ₗ[K] V) (n : ℕ)
    (x : intrinsicDegreePiece K U n) :
    (degreePieceCongr e n x : SymmetricAlgebra K V) =
      SHIGURE.symmetricMap U e.toLinearMap x := rfl

end Congr

variable (S : Submonoid R) [IsLocalization S A] (f : M →ₗ[R] N) [IsLocalizedModule S f]

/-- The actual symmetric quotient of any localized module is its tensor base change. -/
def symDegreeLocalizedModuleEquiv (n : ℕ) :
    A ⊗[R] SymmetricDegree R M n ≃ₗ[A] SymmetricDegree A N n :=
  (symDegreeBaseChangeEquiv n).trans
    (symPowerCongr (ι := ULift.{u} (Fin n)) (IsLocalizedModule.isBaseChange S A f).equiv)

/-- The tensor comparison uses exactly the given localized-module map. -/
theorem symDegreeLocalizedModuleEquiv_one_tmul (n : ℕ) (x : SymmetricDegree R M n) :
    symDegreeLocalizedModuleEquiv S f n ((1 : A) ⊗ₜ[R] x) =
      symDegreeLocalizedModuleMap f n x := by
  have h :
      ((symDegreeLocalizedModuleEquiv S f n).toLinearMap.restrictScalars R).comp
        (TensorProduct.mk R A (SymmetricDegree R M n) 1) =
        symDegreeLocalizedModuleMap f n := by
    apply symPowerLinearMap_ext
    intro y
    change symPowerMap (IsLocalizedModule.isBaseChange S A f).equiv.toLinearMap
        (symDegreeBaseChangeEquiv n ((1 : A) ⊗ₜ[R] SymmetricPower.tprod R y)) =
      symDegreeLocalizedModuleMap f n (SymmetricPower.tprod R y)
    rw [symDegreeBaseChangeEquiv_tmul_tprod, one_smul, symPowerMap_tprod,
      symDegreeLocalizedModuleMap_tprod]
    congr 1
    funext i
    exact (IsBaseChange.equiv_tmul _ 1 (y i)).trans (one_smul A (f (y i)))
  exact LinearMap.congr_fun h x

/-- The actual symmetric quotient commutes with module localization in every degree. -/
theorem isLocalizedModule_symDegree (n : ℕ) :
    IsLocalizedModule S (symDegreeLocalizedModuleMap (A := A) f n) :=
  (isLocalizedModule_iff_isBaseChange S A _).mpr
    (IsBaseChange.of_equiv (symDegreeLocalizedModuleEquiv S f n)
      (symDegreeLocalizedModuleEquiv_one_tmul S f n))

section Projective

variable [Module.Projective R M]

/-- Localization of the intrinsic degree piece on a projective affine chart. -/
def degreePieceLocalizedModuleEquiv (n : ℕ) :
    A ⊗[R] intrinsicDegreePiece R M n ≃ₗ[A] intrinsicDegreePiece A N n :=
  (degreePieceBaseChangeEquiv n).trans
    (degreePieceCongr (IsLocalizedModule.isBaseChange S A f).equiv n)

/-- The intrinsic-degree tensor comparison agrees with the canonical restriction. -/
theorem degreePieceLocalizedModuleEquiv_one_tmul (n : ℕ)
    (x : intrinsicDegreePiece R M n) :
    degreePieceLocalizedModuleEquiv S f n ((1 : A) ⊗ₜ[R] x) =
      degreePieceLocalizedModuleMap f n x := by
  apply Subtype.ext
  change SHIGURE.symmetricMap (A ⊗[R] M) (IsLocalizedModule.isBaseChange S A f).equiv.toLinearMap
      (degreePieceBaseChangeEquiv n ((1 : A) ⊗ₜ[R] x) : SymmetricAlgebra A (A ⊗[R] M)) =
    SHIGURE.symmetricLocalizedModuleMap A M f x
  have h := LinearMap.congr_fun (degreePieceBaseChangeEquiv_subtype (R := R) (S := A) (M := M) n)
    ((1 : A) ⊗ₜ[R] x)
  change (degreePieceBaseChangeEquiv n ((1 : A) ⊗ₜ[R] x) : SymmetricAlgebra A (A ⊗[R] M)) =
    SHIGURE.baseChangeSymmetric A M ((1 : A) ⊗ₜ[R] (x : SymmetricAlgebra R M)) at h
  rw [h]
  exact SHIGURE.symmetricLocalizedModuleEquiv_one_tmul A M S f x

/-- Canonical intrinsic degree restriction is a module localization.
The only projectivity assumption is on the original affine-chart module. -/
theorem isLocalizedModule_intrinsicDegreePiece (n : ℕ) :
    IsLocalizedModule S (degreePieceLocalizedModuleMap (A := A) f n) :=
  (isLocalizedModule_iff_isBaseChange S A _).mpr
    (IsBaseChange.of_equiv (degreePieceLocalizedModuleEquiv S f n)
      (degreePieceLocalizedModuleEquiv_one_tmul S f n))

end Projective

end SHIGURE.PolynomialRealizations
