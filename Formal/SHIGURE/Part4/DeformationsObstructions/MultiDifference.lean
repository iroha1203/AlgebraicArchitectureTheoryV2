import Formal.SHIGURE.Part4.DeformationsObstructions.MultiShift

/-! # The residual difference formula of Theorem 12.16(2) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] {S : Generators k A ι}
variable [Fintype ι] {u v w : Tangent S}
namespace Corrections
variable (c : Corrections S u v w)

/-- Tangent changes in the three pair corrections contribute independently
to the residual, through the complementary arguments of B. -/
theorem shift_residual (a b d : Tangent S) :
    (c.shift a b d).residual = c.residual +
      (binary S u d + binary S v b + binary S w a) := by
  apply read_ext
  intro p
  change read S (c.shift a b d).residual p =
    read S c.residual p + (read S (binary S u d) p + read S (binary S v b) p +
      read S (binary S w a) p)
  rw [residual_apply,residual_apply,binary_apply,binary_apply,binary_apply]
  simp only [value_eq,shift_x,shift_y,shift_z,Terms.residual_eq]
  have h := symmetric (center S) p.val
  rw [(h.second_right u.val).add,(h.second_right v.val).add,(h.second_right w.val).add]
  ac_rfl

/-- Passing to O takes this difference to the sum of the three
corresponding mixed obstruction classes. -/
theorem shift_class (a b d : Tangent S) :
    classOf S (c.shift a b d).residual = classOf S c.residual +
      (mixed S u d + mixed S v b + mixed S w a) := by
  rw [shift_residual,map_add,map_add,map_add]
  rfl

end Corrections

end SHIGURE.Mixed
