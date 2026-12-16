import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderFiber

/-!
# Two rational points of the union of the axes in §12.3

The same product equation has a nonzero row at the first point and
a zero row at the origin. The direction along the second axis separates
the two deformation problems.
-/

noncomputable section
namespace SHIGURE.FirstOrder.Axes
open MvPolynomial RationalPoint
variable (k : Type*) [Field k]

/-- The product Law on a plane, indexed by a single row. -/
def law (_ : Unit) : MvPolynomial (Fin 2) k := X 0 * X 1

/-- The ideal of the union of the two coordinate axes. -/
abbrev equations := Ideal.span (Set.range (law k))

/-- Every point on the first axis is a rational point of this scheme. -/
theorem on_axis (a : k) : equations k ≤ pointIdeal ![a, 0] := by
  apply Ideal.span_le.mpr
  rintro _ ⟨_, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  simp [law]

/-- Both partial derivatives, computed before imposing the equation. -/
theorem jacobian_row (a b : k) :
    row ![a, b] (law k ()) = ![b, a] := by
  rw [law, row_mul, row_X, row_X, aeval_X, aeval_X]
  funext i
  fin_cases i <;> simp

/-- The first-axis point has a prescribed second coordinate to first order. -/
theorem direction (a : k) (v : Fin 2 → k) :
    v ∈ Directions ![a, 0] (law k) ↔ a * v 1 = 0 := by
  change (jacobian ![a, 0] (law k)).mulVec v = 0 ↔ _
  have e : (jacobian ![a, 0] (law k)).mulVec v () = a * v 1 := by
    rw [jacobian_apply, jacobian_row]
    simp [dotProduct, Fin.sum_univ_two]
  exact ⟨fun h => e.symm.trans (congrFun h ()), fun h => funext fun | () => e.trans h⟩

/-- The vertical direction lifts at the origin but fails at the point (1,0). -/
theorem vertical :
    (![0, 1] : Fin 2 → k) ∈ Directions ![0, 0] (law k) ∧
    (![0, 1] : Fin 2 → k) ∉ Directions ![1, 0] (law k) := by
  exact ⟨(direction k 0 _).mpr (zero_mul _), fun h => by simpa using (direction k 1 _).mp h⟩

/-- All directions satisfying the product equation are realized by actual dual-number lifts. -/
def deformations (a : k) :
    Directions ![a, 0] (law k) ≃ Deformations ![a, 0] (equations k) (on_axis k a) :=
  tangent _ _ _ (on_axis k a) rfl

end SHIGURE.FirstOrder.Axes
