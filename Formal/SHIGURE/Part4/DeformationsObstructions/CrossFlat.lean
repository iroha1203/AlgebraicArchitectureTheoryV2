import Formal.SHIGURE.Part4.DeformationsObstructions.CrossCover
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossDelta

/-!
# Vanishing for a flat first argument (Theorem 12.9)

Implementation notes. Keep the first-variable resolution of Appendix C.3.
The coefficient sequence of a free cover shifts the problem down by one
degree. At degree one use preservation of the injection by the flat module.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory

universe u
variable {R : Type u} [CommRing R] (X M : ModuleCat.{u} R)

/-- Flatness of the first module suffices in the same Tor convention as C.3. -/
theorem tor_flat_first [Module.Flat R X] (n : ℕ) :
    Limits.IsZero (tor X M (n+1)) := by
  induction n generalizing M with
  | zero =>
    haveI := coverSequence_flat M
    apply ModuleCat.isZero_iff_subsingleton.mpr
    constructor
    intro x y
    apply connecting_injective X (coverSequence_exact M)
    rw [connecting_eq_zero_of_flat]
    rfl
  | succ n ih =>
    haveI := coverSequence_flat M
    haveI := ModuleCat.subsingleton_of_isZero (ih (coverSequence M).X₁)
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact (delta_injective X (coverSequence_exact M) (n+1)).subsingleton

end SHIGURE.DerivedTensor
