import Formal.SHIGURE.Part2.Tensor.ScalarChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Linear conditions on the coefficient records of Definition 10.7

## Implementation notes

Use the scalar extension of Part II so that the same universal condition
applies to the inclusions of domains. The left inverse is carried as
specified data. Its equation is transported by the same base change as
the original map.
-/

noncomputable section
namespace SHIGURE.LocalFlat
open TensorRealization TensorProduct
universe u
variable {k : Type u} [CommRing k] {M N : Type u}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (R : Type u) [CommRing R] [Algebra k R] (f : M →ₗ[k] N)

/-- A designated retraction is retained under every permitted coefficient change. -/
theorem split (g : N →ₗ[k] M) (e : g.comp f = LinearMap.id) :
    (g.baseChange R).comp (f.baseChange R) = LinearMap.id ∧
      Function.Injective (f.baseChange R) := by
  refine ⟨?_, universallyInjective_of_retraction f g e R⟩
  rw [← LinearMap.baseChange_comp, e, LinearMap.baseChange_id]

/-- A single flat coefficient change preserves ordinary injectivity. -/
theorem flat [Module.Flat k R] (h : Function.Injective f) :
    Function.Injective (f.baseChange R) :=
  Module.Flat.lTensor_preserves_injective_linearMap f h

/-- Faithfully flat detection of the three linear conditions of Definition 10.7. -/
theorem detect [Module.FaithfullyFlat k R] :
    (Function.Injective (f.baseChange R) ↔ Function.Injective f) ∧
    (Function.Surjective (f.baseChange R) ↔ Function.Surjective f) ∧
    (Function.Bijective (f.baseChange R) ↔ Function.Bijective f) :=
  ⟨Module.FaithfullyFlat.lTensor_injective_iff_injective k R f,
    Module.FaithfullyFlat.lTensor_surjective_iff_surjective k R f,
    Module.FaithfullyFlat.lTensor_bijective_iff_bijective k R f⟩

end SHIGURE.LocalFlat
