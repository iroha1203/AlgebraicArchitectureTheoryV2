import Formal.SHIGURE.Part4.HomologicalFoundations.FreeResolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Testing the first stage of the free resolution (Appendix C.3)

Implementation notes. The generator indexed by the zero element maps to
zero. Its own coordinate distinguishes it from the zero vector, so this
cover has nontrivial relations even on a free module.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory ModuleCat

universe u
variable {R : Type u} [CommRing R] (X : ModuleCat.{u} R)

/-- The generator for zero is itself a relation. -/
theorem generator_zero_relation : cover X (freeMk (0 : X)) = 0 :=
  cover_generator _

/-- Surjectivity in C.3 does not give injectivity, even when X is zero. -/
theorem cover_not_injective [Nontrivial R] : ¬Function.Injective (cover X) := by
  intro h
  have hz := h ((generator_zero_relation X).trans (map_zero (cover X).hom).symm)
  change (Finsupp.single (0 : X) (1 : R) : X →₀ R) = 0 at hz
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using DFunLike.congr_fun hz (0 : X))

/-- The first differential really meets that relation in the chosen complex. -/
theorem generator_zero_boundary :
    ∃ y, ((freeChain X).d 1 0) y = freeMk (0 : X) := by
  rw [freeChain_d]
  exact (ShortComplex.moduleCat_exact_iff _).mp (exact_next (cover X))
    (freeMk (0 : X)) (generator_zero_relation X)

end SHIGURE.DerivedTensor
