import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCorrections
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleLine

/-! # The residual after choosing pair corrections in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] {S : Generators k A ι}
variable [Fintype ι] {u v w : Tangent S}
namespace Corrections
variable (c : Corrections S u v w)

/-- Evaluate the scalar formula with indices 23, 13 and 12 complementary
to the first, second and third arguments of B. -/
def value (p : MvPolynomial ι k) : k :=
  (terms (center S) p).residual u.val v.val w.val c.x c.y c.z

/-- The corrected coordinates with a possible third-order term. -/
def inputs (t : Ambient ι k) : ι → Triple k :=
  tripleAt (center S) u.val v.val w.val c.x c.y c.z t

/-- Recover the scalar formula before forming its class. -/
theorem value_eq (p : MvPolynomial ι k) : c.value p =
    (terms (center S) p).residual u.val v.val w.val c.x c.y c.z := rfl

/-- Input tuple for the expansion of an arbitrary polynomial. -/
theorem inputs_eq (t : Ambient ι k) : c.inputs t =
    tripleAt (center S) u.val v.val w.val c.x c.y c.z t := rfl

/-- All lower terms vanish on a relation. The remaining term changes
by exactly Jt under a final correction. -/
theorem evaluate (t : Ambient ι k) (p : S.toExtension.ker) :
    aeval (c.inputs t) p.val = (tripleTop k).line
      (c.value p.val + read S (jacobian S t) p) := by
  rw [inputs,(expands (center S) p.val).three,center_zero,tangent_zero,tangent_zero,
    tangent_zero,← pair_correction,← pair_correction,← pair_correction,c.xy,c.xz,c.yz,
    jacobian_apply]
  rfl

/-- With the top correction set to zero the residual is exactly r_w. -/
theorem uncorrected (p : S.toExtension.ker) :
    aeval (c.inputs 0) p.val = (tripleTop k).line (c.value p.val) := by
  rw [c.evaluate,map_zero,show read S 0 p = 0 from rfl,add_zero]

end Corrections

end SHIGURE.Mixed
