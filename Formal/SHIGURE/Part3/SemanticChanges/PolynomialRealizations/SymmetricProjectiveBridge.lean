import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FreeSymmetricDegreeBridge
import Mathlib.Algebra.Module.Projective

/-! # Actual symmetric degrees of projective modules

For the affine charts in Proposition 7.9(3), the canonical product map
identifies actual symmetric tensor powers with intrinsic submodules of the
existing symmetric algebra. Its injectivity is generated from the free
case using mathlib's projective splitting. The degree equivalence retains
the canonical product as its forward map.

## Implementation notes

Projectivity is the usual affine-chart hypothesis supplied by a locally
free module sheaf. A splitting is used only in the proof of injectivity;
the actual product map and the resulting inverse by uniqueness do not
choose a basis or splitting. No projectivity hypothesis is imposed on a
module of global sections of a general scheme.
-/

universe u v w
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]

/-- The canonical product is injective for a projective module.
The free injectivity theorem is applied to the explicit free ambient
module in `Module.projective_def`, rather than assumed as an input. -/
theorem symPowerToAlgebra_injective_of_projective [Module.Projective R M] (n : ℕ) :
    Function.Injective (symPowerToAlgebra R M n) := by
  obtain ⟨i, hi⟩ := (Module.projective_def (R := R) (P := M)).mp inferInstance
  let r : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R (id : M → M)
  have hri : r.comp i = LinearMap.id := LinearMap.ext hi
  intro x y hxy
  apply symPowerMap_injective_of_retraction i r hri
  apply symPowerToAlgebra_injective_of_basis (Finsupp.basisSingleOne (ι := M) (R := R)) n
  calc
    symPowerToAlgebra R (M →₀ R) n (symPowerMap i x) =
        SHIGURE.symmetricMap M i (symPowerToAlgebra R M n x) :=
      symPowerToAlgebra_natural_apply i n x
    _ = SHIGURE.symmetricMap M i (symPowerToAlgebra R M n y) := congrArg _ hxy
    _ = symPowerToAlgebra R (M →₀ R) n (symPowerMap i y) :=
      (symPowerToAlgebra_natural_apply i n y).symm

/-- The actual degree-n symmetric quotient equals the intrinsic degree
submodule for the projective affine-chart modules of Proposition 7.9(3). -/
def symPowerDegreeEquiv [Module.Projective R M] (n : ℕ) :
    SymmetricDegree R M n ≃ₗ[R] intrinsicDegreePiece R M n :=
  LinearEquiv.ofBijective (symPowerToDegreePiece n)
    ⟨fun _ _ h => symPowerToAlgebra_injective_of_projective n (congrArg Subtype.val h),
      symPowerToDegreePiece_surjective n⟩

/-- The projective equivalence is the canonical algebra product on every element. -/
@[simp] theorem symPowerDegreeEquiv_coe [Module.Projective R M] (n : ℕ)
    (x : SymmetricDegree R M n) :
    (symPowerDegreeEquiv n x : SymmetricAlgebra R M) = symPowerToAlgebra R M n x := rfl

/-- Every pure tensor maps to the product of its actual algebra generators. -/
@[simp] theorem symPowerDegreeEquiv_tprod [Module.Projective R M] (n : ℕ)
    (x : ULift.{u} (Fin n) → M) :
    (symPowerDegreeEquiv n (SymmetricPower.tprod R x) : SymmetricAlgebra R M) =
      ∏ i, SymmetricAlgebra.ι R M (x i) :=
  symPowerToAlgebra_tprod R M n x

/-- The equivalence's inverse recovers the actual quotient from its
canonical product, with no choice of splitting in the statement. -/
@[simp] theorem symPowerDegreeEquiv_symm_product [Module.Projective R M] (n : ℕ)
    (x : SymmetricDegree R M n) :
    (symPowerDegreeEquiv n).symm (symPowerToDegreePiece n x) = x :=
  (symPowerDegreeEquiv n).symm_apply_apply x

/-- The full degree equivalence commutes with every affine module map,
and hence with changes between projective affine charts. -/
theorem symPowerDegreeEquiv_natural [Module.Projective R M] [Module.Projective R N]
    (f : M →ₗ[R] N) (n : ℕ) (x : SymmetricDegree R M n) :
    degreePieceMap f n (symPowerDegreeEquiv n x) =
      symPowerDegreeEquiv n (symPowerMap f x) :=
  degreePieceMap_toDegreePiece f n x

/-- Inverse recovery is natural too, so independent choices of free
splitting cannot change the recovered actual symmetric tensor. -/
theorem symPowerDegreeEquiv_symm_natural
    [Module.Projective R M] [Module.Projective R N]
    (f : M →ₗ[R] N) (n : ℕ) (x : intrinsicDegreePiece R M n) :
    symPowerMap f ((symPowerDegreeEquiv n).symm x) =
      (symPowerDegreeEquiv n).symm (degreePieceMap f n x) := by
  apply (symPowerDegreeEquiv n).injective
  rw [← symPowerDegreeEquiv_natural, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end SHIGURE.PolynomialRealizations
