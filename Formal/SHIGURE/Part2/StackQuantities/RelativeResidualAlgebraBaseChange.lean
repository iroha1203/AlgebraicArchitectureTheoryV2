import Mathlib.RingTheory.TensorProduct.Maps

/-! # Algebra scalar extension from actual module comparisons

A scalar-preserving ring map and a genuine scalar-extension equivalence
of its underlying modules determine the actual algebra scalar extension.
This turns the original Cartesian ambient-module comparison into the ring
comparison needed for residual image ideals, without flatness.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGeometry
open scoped TensorProduct
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (S : Type u) [CommRing S] [Algebra R S]
    {B : Type u} [CommRing B] [Algebra S B]

/-- The original ring-unit map extends to the tensor algebra through
its given compatibility with the original scalar maps. -/
def baseChangeRingHom (f : A →+* B)
    (scalar : ∀ r, f (algebraMap R A r) = algebraMap S B (algebraMap R S r)) :
    S ⊗[R] A →ₐ[S] B := by
  letI : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' (by rfl)
  let g : A →ₐ[R] B := { f with commutes' := scalar }
  exact Algebra.TensorProduct.lift (Algebra.ofId S B) g (fun _ _ => Commute.all _ _)

/-- Unit tensors retain the original ring map under its actual tensor lift. -/
theorem baseChangeRingHom_unit (f : A →+* B)
    (scalar : ∀ r, f (algebraMap R A r) = algebraMap S B (algebraMap R S r)) (a : A) :
    baseChangeRingHom S f scalar (1 ⊗ₜ[R] a) = f a := by
  simp only [baseChangeRingHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

/-- An actual scalar-extension module comparison equals the tensor-ring
lift when both retain the original unit section map. -/
theorem baseChangeRingHom_eq_linear (f : A →+* B)
    (scalar : ∀ r, f (algebraMap R A r) = algebraMap S B (algebraMap R S r))
    (e : S ⊗[R] A ≃ₗ[S] B) (unit : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    (baseChangeRingHom S f scalar).toLinearMap = e.toLinearMap := by
  letI : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' (by rfl)
  apply TensorProduct.AlgebraTensorModule.ext
  intro s a
  have hs : s ⊗ₜ[R] a = s • ((1 : S) ⊗ₜ[R] a) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rewrite [hs]
  simp only [LinearMap.map_smul]
  exact congrArg (s • ·) ((baseChangeRingHom_unit S f scalar a).trans (unit a).symm)

/-- The original module scalar-extension isomorphism supplies bijectivity
of the actual tensor-algebra lift; no flatness hypothesis is introduced. -/
def baseChangeAlgEquivOfLinear (f : A →+* B)
    (scalar : ∀ r, f (algebraMap R A r) = algebraMap S B (algebraMap R S r))
    (e : S ⊗[R] A ≃ₗ[S] B) (unit : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    S ⊗[R] A ≃ₐ[S] B := by
  apply AlgEquiv.ofBijective (baseChangeRingHom S f scalar)
  change Function.Bijective (baseChangeRingHom S f scalar).toLinearMap
  rewrite [baseChangeRingHom_eq_linear S f scalar e unit]
  exact e.bijective

/-- The scalar-preserving algebra comparison keeps the original module comparison on every element. -/
theorem baseChangeAlgEquivOfLinear_apply (f : A →+* B)
    (scalar : ∀ r, f (algebraMap R A r) = algebraMap S B (algebraMap R S r))
    (e : S ⊗[R] A ≃ₗ[S] B) (unit : ∀ a, e (1 ⊗ₜ[R] a) = f a) (x : S ⊗[R] A) :
    baseChangeAlgEquivOfLinear S f scalar e unit x = e x := by
  exact LinearMap.congr_fun (baseChangeRingHom_eq_linear S f scalar e unit) x

/-- The algebra comparison's original right-unit ring map is the given coordinate map. -/
theorem baseChangeAlgEquivOfLinear_unit (f : A →+* B)
    (scalar : ∀ r, f (algebraMap R A r) = algebraMap S B (algebraMap R S r))
    (e : S ⊗[R] A ≃ₗ[S] B) (unit : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    (baseChangeAlgEquivOfLinear S f scalar e unit).toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom = f := by
  apply RingHom.ext
  intro a
  exact baseChangeRingHom_unit S f scalar a

end SHIGURE.StackQuantities.ResidualGeometry
