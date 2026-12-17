import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedData

/-! # The four values and the specified class of the normalized solution -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

variable (m : ℕ) [NeZero m]

/-- The order of the entries is 01, 12, 23, 03. In the last slot the
later lift takes the value one at the beginning of the first edge. -/
theorem four_values :
    let r := edges m ((lifts m).difference (normalized m))
    r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 ∧ r 3 = 1 := by
  dsimp only
  simp only [edges_apply,read_difference]
  change number m 1 1 - number m 0 1 = 0 ∧ number m 2 2 - number m 1 2 = 0 ∧
    number m 3 3 - number m 2 3 = 0 ∧ number m 3 0 - number m 0 0 = 1
  simp [number,label]

/-- Evaluation of the specified equation class of this actual cyclic family. -/
theorem equation_value : signed m (lifts m).specified = -1 := by
  rw [(lifts m).compute (normalized m),Lifts.obstruction,signed_class]
  change total m (edges m ((lifts m).difference (normalized m))) = _
  obtain ⟨a,b,c,d⟩ := four_values m
  rw [total_apply,a,b,c,d,zero_add,zero_add,zero_sub]

end SHIGURE.Rotation.Square
