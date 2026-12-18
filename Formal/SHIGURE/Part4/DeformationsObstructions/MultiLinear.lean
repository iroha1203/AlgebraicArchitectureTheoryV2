import Formal.SHIGURE.Part4.DeformationsObstructions.MultiForms

/-! # Linearity in each direction of Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)
namespace Terms
variable {a p} {F G : Terms ι k}

/-- Bundle one slot into a linear map, including the value at zero. -/
def Form.linear {f : (ι → k) → k} (h : Form f) : (ι → k) →ₗ[k] k where
  toFun := f
  map_add' := h.add
  map_smul' := h.scale

/-- Evaluation at zero can be used to suppress corrections. -/
theorem Form.zero {f : (ι → k) → k} (h : Form f) : f 0 = 0 := h.linear.map_zero

/-- Linearity of the second argument follows by a transposition. -/
theorem Symmetric.second_right (h : F.Symmetric) (v : ι → k) : Form (F.b v) := by
  rw [show F.b v = fun u => F.b u v from funext (h.swap v)]
  exact h.second v

/-- Linearity in the middle argument of the third coefficient. -/
theorem Symmetric.third_middle (h : F.Symmetric) (u w : ι → k) :
    Form (fun v => F.c u v w) := by
  rw [show (fun v => F.c u v w) = (fun v => F.c v u w) from funext fun v => h.left u v w]
  exact h.third u w

/-- Linearity in the final argument of the third coefficient. -/
theorem Symmetric.third_right (h : F.Symmetric) (u v : ι → k) : Form (F.c u v) := by
  rw [show F.c u v = fun w => F.c u w v from funext (h.right u v)]
  exact h.third_middle u v

end Terms

end SHIGURE.Mixed
