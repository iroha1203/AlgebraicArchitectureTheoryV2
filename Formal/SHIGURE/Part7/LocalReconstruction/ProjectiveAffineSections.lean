import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSpectrumTests
import Formal.SHIGURE.Part2.Schemes.AffineAlgebraIdeals
import Formal.SHIGURE.Part2.Schemes.ModuleTensorComparisons

/-! # Agreement with the affine tensor comparison of Part 2

## Implementation notes

The affine pullback in Part 2 is the tilde comparison followed by the
canonical identification of the extension-of-scalars module with the tensor
product. We prove the equality on the coefficient-unit sections first and
extend by linearity. This also identifies the affine specialization of the
all-test point equivalence, including under nonflat base change.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent
  CoefficientDescent
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
  (S : Type u) [CommRing S] [Algebra R S]

/-- The actual scalar extension of the original module, as a module over the test ring. -/
abbrev tensorCarrier (M : ModuleCat.{u} R) : ModuleCat.{u} S :=
  ModuleCat.of S (S ⊗[R] M)

/-- Use the original Part 2 tensor pullback isomorphism on the original spectrum map. -/
def affineIso (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback (affine R S)).obj (sheaf M) ≅ sheaf (tensorCarrier S M) :=
  AffineAlgebraIdeals.tensorPullbackIso (.of R) (.of S) M

/-- The component of the composite natural isomorphism before applying sections. -/
private theorem affineIso_hom (M : ModuleCat.{u} R) :
    (affineIso S M).hom =
      (tildePullbackIso (CommRingCat.ofHom (algebraMap R S))).hom.app M ≫
        (tilde.functor (.of S)).map (extendScalarsTensorIso (B := S) M).hom := rfl

/-- Evaluate an abstract composite on global sections before specializing the two maps. -/
private theorem top_comp {X : Scheme.{u}} {E F G : X.Modules} (k : E ⟶ F) (l : F ⟶ G)
    (x : E.val.obj (op ⊤)) :
    (k ≫ l).val.app (op ⊤) x = l.val.app (op ⊤) (k.val.app (op ⊤) x) := rfl

/-- The given comparison sends the pullback-unit section to the generator in the
actual tensor module, without requiring a choice of free basis. -/
theorem affineIso_testSection (m : M) :
    (affineIso S M).hom.val.app (op ⊤) (testSection (affine R S) M m) =
      baseSection (tensorCarrier S M) ((1 : S) ⊗ₜ[R] m) := by
  let a : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  have unit : ((tildePullbackIso a).hom.app M).val.app (op ⊤)
      (testSection (affine R S) M m) =
    baseSection ((ModuleCat.extendScalars (algebraMap R S)).obj M)
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M m) :=
    affineTildePullbackIso_unit_top a M m
  rw [affineIso_hom, top_comp]
  let k := (extendScalarsTensorIso (B := S) M).hom
  exact (congrArg (fun x => ((tilde.functor (.of S)).map k).val.app (op ⊤) x) unit).trans
    ((baseSection_map k _).trans (congrArg (baseSection (tensorCarrier S M))
      (extendScalarsTensorIso_unit (B := S) M m)))

/-- The map induced on global sections is linear over the actual ring of functions. -/
private def topAction {X : Scheme.{u}} {E F : X.Modules} (k : E ⟶ F) :
    E.val.obj (op ⊤) →ₗ[Γ(X, ⊤)] F.val.obj (op ⊤) :=
  (k.val.app (op ⊤)).hom

/-- Scalar multiplication in the target tensor module agrees with the tilde unit. -/
private theorem affineIso_scale (s : S) (m : M) :
    (Scheme.ΓSpecIso (.of S)).inv s • baseSection (tensorCarrier S M) ((1 : S) ⊗ₜ[R] m) =
      baseSection (tensorCarrier S M) (s ⊗ₜ[R] m) := by
  have h := baseSection_smul (M := tensorCarrier S M) s ((1 : S) ⊗ₜ[R] m)
  have e : s • ((1 : S) ⊗ₜ[R] m) = s ⊗ₜ[R] m := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact h.symm.trans (congrArg (baseSection (tensorCarrier S M)) e)

/-- On pure tensors, act first by the usual affine map on functions and then by the
canonical linear extension of the coefficient-unit comparison. -/
theorem affineIso_tmul (s : S) (m : M) :
    (affineIso S M).hom.val.app (op ⊤)
      (sectionMap (affine R S) M (push M (spectrumMap R S) (s ⊗ₜ[R] m))) =
        baseSection (tensorCarrier S M) (s ⊗ₜ[R] m) := by
  rw [push_tmul, sectionMap_tmul, spectrumMap_apply]
  exact ((topAction (affineIso S M).hom).map_smul ((Scheme.ΓSpecIso (.of S)).inv s)
    (testSection (affine R S) M m)).trans (by
      change (Scheme.ΓSpecIso (.of S)).inv s •
        (affineIso S M).hom.val.app (op ⊤) (testSection (affine R S) M m) =
          baseSection (tensorCarrier S M) (s ⊗ₜ[R] m)
      rw [affineIso_testSection]
      exact affineIso_scale S s m)

/-- Every original tensor is recovered as its own section under the actual affine identification. -/
theorem affineIso_sectionMap (x : S ⊗[R] M) :
    (affineIso S M).hom.val.app (op ⊤)
      (sectionMap (affine R S) M (push M (spectrumMap R S) x)) =
        baseSection (tensorCarrier S M) x := by
  change topAction (affineIso S M).hom (sectionMap (affine R S) M
    (push M (spectrumMap R S) x)) = baseSection (tensorCarrier S M) x
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact (map_zero ((tilde.adjunction (R := .of S)).unit.app (tensorCarrier S M)).hom).symm
  | tmul s m => exact affineIso_tmul S s m
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact (baseSection_add (M := tensorCarrier S M) x y).symm

/-- Theorem 22.2a(3). The actual module point over Spec S reads the given scalar extension
under precisely the canonical Part 2 coefficient comparison. -/
theorem affineIso_point [Module.Finite R M] [Module.Projective R M] (x : S ⊗[R] M) :
    (affineIso S M).hom.val.app (op ⊤)
      (modulePointTopEquiv (sheaf M) (affine R S) (spectrumPoints M S x)) =
        baseSection (tensorCarrier S M) x := by
  rw [spectrumPoints_apply, pointEquiv_top]
  exact affineIso_sectionMap S x

/-- All linear comparisons act by their actual base-change map under the same identification. -/
theorem affineIso_map (k : M ⟶ N) :
    (Scheme.Modules.pullback (affine R S)).map ((tilde.functor (.of R)).map k) ≫
        (affineIso S N).hom =
      (affineIso S M).hom ≫ (tilde.functor (.of S)).map
        (ModuleCat.ofHom (X := tensorCarrier S M) (Y := tensorCarrier S N)
          (k.hom.baseChange S)) :=
  AffineAlgebraIdeals.tensorPullbackIso_naturality (.of R) (.of S) k

/-- The notation with scalars on the right in Theorem 22.2a(3) is related to the
library convention by the canonical symmetry, with the same underlying test points. -/
def rightPoints (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    M ⊗[R] S ≃ ModulePoint (sheaf M) (affine R S) :=
  (TensorProduct.comm R M S).toEquiv.trans (spectrumPoints M S)

/-- In the right-scalar convention every algebra map acts on precisely the second factor. -/
theorem rightPoints_natural {T : Type u} [CommRing T] [Algebra R T]
    [Module.Finite R M] [Module.Projective R M] (f : S →ₐ[R] T) (x : M ⊗[R] S) :
    modulePointPullbackOver (affineMap f) (sheaf M) (rightPoints S M x) =
      rightPoints T M (TensorProduct.map LinearMap.id f.toLinearMap x) := by
  simp only [rightPoints, Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  rw [spectrumPoints_natural]
  exact congrArg (spectrumPoints M T)
    (TensorProduct.map_comm f.toLinearMap (LinearMap.id : M →ₗ[R] M) x)

/-- A right-scalar simple tensor gives its original affine section in the Part 2 comparison. -/
theorem rightPoints_tmul [Module.Finite R M] [Module.Projective R M] (m : M) (s : S) :
    (affineIso S M).hom.val.app (op ⊤)
      (modulePointTopEquiv (sheaf M) (affine R S) (rightPoints S M (m ⊗ₜ[R] s))) =
        baseSection (tensorCarrier S M) (s ⊗ₜ[R] m) :=
  by
    simp only [rightPoints, Equiv.trans_apply, LinearEquiv.coe_toEquiv, TensorProduct.comm_tmul]
    exact affineIso_point S (s ⊗ₜ[R] m)

end

end SHIGURE.Reconstruction.ProjectiveTests
