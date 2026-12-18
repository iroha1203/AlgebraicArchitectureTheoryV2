import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPointClass
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPointZero
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSpaceTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairLine

/-! # A nonzero highest coefficient representing zero in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
variable (k : Type) [CommRing k]

namespace Test
open MvPolynomial

/-- The unique point over k in the first-order quotient. -/
def simple : Based (pairTop k) k where
  point := Algebra.ofId _ _
  origin a := (pairTop k).base.commutes a

/-- For the presentation with a single redundant variable, a lift by the
top monomial is compatible with exactly the same lower point as zero. -/
theorem compatible (i : Unit) :
    (simple k).point ((origin k).val i) = (pairTop k).project ((pairTop k).line 1) := by
  change (simple k).point (aeval (0 : Unit → k) (X i)) = _
  rw [aeval_X,Pi.zero_apply,map_zero,eq_comm,← RingHom.mem_ker,TopLine.kernel,TopLine.mem]
  exact ⟨1,rfl⟩

/-- Its residual on the coordinate is one, even though the class vanishes
because the point lifts by the structural map. -/
theorem coefficient_one :
    let r := (simple k).representative (origin k) (fun _ => (pairTop k).line 1) (compatible k)
    read (origin k) r (coordinate k) = 1 ∧ classOf (origin k) r = 0 := by
  dsimp only
  constructor
  · apply (pairTop k).faithful
    rw [Based.read_representative]
    exact aeval_X _ ()
  · rw [Based.representative_class,Based.specified_zero]
    exact ⟨Algebra.ofId _ _,AlgHom.ext fun a => (pairTop k).project.commutes a⟩

end Test

end SHIGURE.Mixed
