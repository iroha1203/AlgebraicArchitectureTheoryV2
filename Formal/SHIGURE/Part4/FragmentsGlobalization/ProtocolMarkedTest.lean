import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolMarked
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolSchemeTest

/-! # Local and global checks for the specified protocol torsor -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Alternating CountableTower

namespace Test

/-- All finite stages and both local fibers have points. There is no global origin. -/
theorem local_only :
    (∀ n, Nonempty (Stage alternating n)) ∧ Nonempty (Y (away 2)) ∧
    Nonempty (Y (away 3)) ∧ IsEmpty (Y ℤ) :=
  ⟨fun n => ⟨(terminal _ n).symm 0⟩,⟨leftPoint⟩,⟨rightPoint⟩,empty_integral⟩

/-- The chosen geometric points fail to glue even though they are actual
solutions on opens covering the base. -/
theorem distinct_points :
    specOverMap fromThree.toIntAlgHom ≫ rightPoint ≠
      specOverMap fromTwo.toIntAlgHom ≫ leftPoint := by
  intro h
  have e : cocycle = 0 := by
    rw [cocycle,h]
    exact Subtype.ext (sub_self _)
  have v := marked_class.2.1
  rw [e] at v
  change (0 : ℚ) = -1 / 3 at v
  norm_num at v

end Test

end SHIGURE.Protocol
