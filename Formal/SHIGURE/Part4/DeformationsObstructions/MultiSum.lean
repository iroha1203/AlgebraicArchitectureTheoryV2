import Formal.SHIGURE.Part4.DeformationsObstructions.MultiStep
import Mathlib.Tactic.Ring

/-! # Constants and sums in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)
namespace Terms
variable {a p} {F G : Terms ι k}

/-- Constants contribute only to the coefficient of one. -/
theorem empty_expands (a : ι → k) (r : k) : Expands a (C r) (empty ι k) := by
  constructor
  · intro u v x
    simp only [aeval_C, pair_constant, pair_eq, empty_d, empty_b, add_zero]
    rfl
  · intro u v w x y z t
    simp only [aeval_C, triple_constant, pair_eq, residual_eq, empty_d, empty_b, empty_c, add_zero]
    rfl

/-- Adding two polynomials adds their coefficients even after correcting the inputs. -/
theorem Expands.plus {q : MvPolynomial ι k} (h : F.Expands a p) (g : G.Expands a q) :
    (F.plus G).Expands a (p + q) := by
  constructor
  · intro u v x
    rw [map_add,h.two,g.two,pack₂_add,map_add,pack₂_eq]
    simp only [plus_d,plus_b,pair_eq,true_and]
    ring
  · intro u v w x y z t
    rw [map_add,h.three,g.three,pack₃_add,map_add,pack₃_eq]
    simp only [plus_d,plus_b,plus_c,pair_eq,residual_eq,true_and]
    exact ⟨by ring, by ring, by ring, by ring⟩

end Terms

end SHIGURE.Mixed
