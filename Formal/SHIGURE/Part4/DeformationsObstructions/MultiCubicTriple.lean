import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubic
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTop

/-! # The permanent cubic coefficient of Example 12.17 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Cubic
open MvPolynomial
variable {k : Type u} [CommRing k]

/-- The four coordinates with arbitrary pair and triple corrections. -/
def adjusted (a b c t : Fin 4 → k) : Fin 4 → Triple k :=
  tripleAt 0 (axes k 0) (axes k 1) (axes k 2) a b c t

/-- The auxiliary coordinate starts in degree two. Hence its square vanishes. -/
theorem fourth (a b c t : Fin 4 → k) : adjusted a b c t 3 ^ 2 = 0 := by
  change pack₃ 0 0 0 0 (a 3) (b 3) (c 3) (t 3) ^ 2 = pack₃ 0 0 0 0 0 0 0 0
  simp only [pow_two,pack₃_mul,zero_mul,mul_zero,add_zero]

/-- The first three coordinates retain the coefficient -1 independently
of all correction terms, even in characteristics two and three. -/
theorem product (a b c t : Fin 4 → k) :
    adjusted a b c t 0 * adjusted a b c t 1 * adjusted a b c t 2 =
      pack₃ 0 0 0 0 0 0 0 (-1 : k) := by
  change pack₃ 0 (-1) 0 0 (a 0) (b 0) (c 0) (t 0) *
    pack₃ 0 0 1 0 (a 1) (b 1) (c 1) (t 1) *
    pack₃ 0 0 0 1 (a 2) (b 2) (c 2) (t 2) = _
  simp only [pack₃_mul,zero_mul,mul_zero,mul_one,add_zero,zero_add]

/-- No assignment with these three directions satisfies the cubic law. -/
theorem failure [Nontrivial k] (a b c t : Fin 4 → k) :
    law (adjusted a b c t) ≠ 0 := by
  rw [law,fourth,product,sub_zero]
  change pack₃ 0 0 0 0 0 0 0 (-1 : k) ≠ pack₃ 0 0 0 0 0 0 0 0
  exact fun h => (neg_ne_zero.mpr one_ne_zero) (pack₃_eq.mp h).2.2.2.2.2.2.2

end Cubic

end SHIGURE.Mixed
