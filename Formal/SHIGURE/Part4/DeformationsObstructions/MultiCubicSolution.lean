import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicPairs
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicTriple

/-! # The polynomial-quotient lifting problem in Example 12.17 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Cubic
open MvPolynomial
variable {k : Type u} [CommRing k]

/-- Allowing all three pair corrections and an arbitrary last correction
still cannot give a solution in the polynomial quotient R₃. -/
theorem impossible (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ ∃ x : Fin 4 → Variables k 3, law x = 0 ∧
      ∃ a b c t, tripleIso k ∘ x = adjusted a b c t := by
  rintro ⟨x,h,a,b,c,t,e⟩
  apply failure a b c t
  rw [← e,law,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,← map_pow,← map_mul,← map_mul,← map_sub]
  exact (congrArg (tripleIso k) h).trans (map_zero _)

end Cubic

end SHIGURE.Mixed
