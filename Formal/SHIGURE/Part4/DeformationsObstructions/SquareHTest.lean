import Formal.SHIGURE.Part4.DeformationsObstructions.SquareHIso

/-! # A sign test distinguishing the two orientations modulo three -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech
namespace Test

/-- A single unit in the closing slot. -/
def lastUnit : (delta (coeff 3) 1).ker :=
  ⟨(edges 3).symm (fun i => if i = 3 then 1 else 0),closed_cochain 3 _⟩

/-- Reading the closing term in the wrong direction would give a different residue. -/
theorem closing_sign : signed 3 (classOf (coeff 3) 1 lastUnit) = -1 ∧
    signed 3 (classOf (coeff 3) 1 lastUnit) ≠ 1 := by
  rw [signed_class]
  simp only [lastUnit,AddEquiv.apply_symm_apply,total_apply]
  decide

end Test
end SHIGURE.Rotation.Square
