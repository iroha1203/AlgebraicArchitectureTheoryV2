import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatData

/-! # Scalar extension of maps and equations in Definition 10.7

Surjections and isomorphisms extend along every coefficient map.
For an equation between two composites, faithful flatness detects
equality by evaluating the extended maps on tensors of the form `1 ⊗ x`.
-/

namespace SHIGURE.LocalFlat

open TensorProduct

universe u

variable {k : Type u} [CommRing k] {M N : Type u}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (R : Type u) [CommRing R] [Algebra k R] (f : M →ₗ[k] N)

/-- The surjectivity condition in Definition 10.7 is stable under arbitrary
coefficient changes by right exactness of tensoring. -/
theorem baseChange_surjective (h : Function.Surjective f) :
    Function.Surjective (f.baseChange R) :=
  LinearMap.lTensor_surjective R h

/-- The isomorphism condition in Definition 10.7 survives arbitrary
coefficient changes by extending the linear equivalence and its inverse. -/
theorem baseChange_bijective (h : Function.Bijective f) :
    Function.Bijective (f.baseChange R) :=
  ((LinearEquiv.ofBijective f h).baseChange k R M N).bijective

/-- The two sides of a linear equation in Definition 10.7 remain equal
after every coefficient change. -/
theorem baseChange_eq (g : M →ₗ[k] N) (h : f = g) :
    f.baseChange R = g.baseChange R :=
  congrArg (LinearMap.baseChange R) h

/-- Faithfully flat detection of the linear equations of Definition 10.7
uses the canonical inclusion of the target module into its scalar extension. -/
theorem baseChange_eq_iff [Module.FaithfullyFlat k R] (g : M →ₗ[k] N) :
    f.baseChange R = g.baseChange R ↔ f = g := by
  refine ⟨fun h ↦ ?_, baseChange_eq R f g⟩
  apply LinearMap.ext
  intro x
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := R) N
  exact LinearMap.congr_fun h ((1 : R) ⊗ₜ[k] x)

end SHIGURE.LocalFlat
