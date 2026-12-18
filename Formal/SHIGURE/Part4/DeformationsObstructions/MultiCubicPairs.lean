import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubic

/-! # All two-direction solutions of Example 12.17 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Cubic
open MvPolynomial
variable {k : Type u} [CommRing k]

/-- With either order of any two directions the third variable is
missing and the auxiliary variable is zero. -/
theorem pair (k : Type u) [CommRing k] (i j : Fin 3) :
    law (pairAt 0 (axes k i) (axes k j) 0) = 0 := by
  have hz : pack₂ 0 0 0 (0 : k) = 0 := rfl
  revert i j
  simp [Fin.forall_fin_succ,law,pairAt_apply,axes,hz]

/-- These solutions give points over the actual polynomial quotient. -/
theorem pair_solution (k : Type u) [CommRing k] (i j : Fin 3) :
    ∃ x : Fin 4 → Variables k 2, law x = 0 ∧
      pairIso k ∘ x = pairAt 0 (axes k i) (axes k j) 0 := by
  let z := pairAt 0 (axes k i) (axes k j) 0
  refine ⟨(pairIso k).symm ∘ z,?_,funext fun t => (pairIso k).apply_symm_apply _⟩
  apply (pairIso k).injective
  rw [map_zero,law,map_sub,map_mul,map_mul,map_pow]
  simp only [Function.comp_apply,AlgEquiv.apply_symm_apply]
  exact pair k i j

end Cubic

end SHIGURE.Mixed
