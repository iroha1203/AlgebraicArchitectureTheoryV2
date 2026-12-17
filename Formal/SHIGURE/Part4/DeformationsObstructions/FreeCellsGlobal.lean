import Formal.SHIGURE.Part4.Ariadne.SectionsData
import Formal.SHIGURE.Part4.Ariadne.ScopeFour

/-! # The free entries of a relative group in Construction 11.2

## Implementation notes

The kernel of restriction to P fixes the entries on P at zero. Use
only the other names as product indices, with the universe lift used by
the four-term complex. Keeping an unrestricted coordinate for every
cell would introduce extra sections on the prescribed part and change
the comparison map.
-/

noncomputable section
namespace SHIGURE.Ariadne.FreeCells
open CategoryTheory Opposite Piece
universe u v w t r
variable {L : Type u} (A : L → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set L)


/-- Names of the non-prescribed cells in a common indexing universe. -/
abbrev Index (P : Set L) := ULift.{w} {x : L // x ∉ P}

/-- Insert zeros at the prescribed cells and retain every free value. -/
def fill (x : ∀ j : Index.{u,w} P, A j.down.val) : Global A P := by
  classical
  refine ⟨fun l => if h : l ∉ P then x ⟨⟨l,h⟩⟩ else 0,?_⟩
  funext i
  exact dif_neg (not_not.mpr i.property)

/-- Restrict the original ambient kernel to its free entries. -/
def ambient : ULift.{w} (Global A P) ≃+ (∀ j : Index.{u,w} P, A j.down.val) where
  toFun x j := x.down.val j.down.val
  invFun x := ⟨fill A P x⟩
  left_inv x := by
    classical
    apply ULift.ext
    apply Subtype.ext
    funext i
    by_cases h : i ∉ P
    · exact dif_pos h
    · exact (dif_neg h).trans
        (congrFun (show cut A P x.down.val = 0 from x.down.property) ⟨i,not_not.mp h⟩).symm
  right_inv x := funext fun j => dif_pos j.down.property
  map_add' _ _ := rfl

/-- Evaluation on a retained coordinate is literal evaluation in the kernel. -/
theorem ambient_apply (x : ULift.{w} (Global A P)) (j : Index.{u,w} P) :
    ambient A P x j = x.down.val j.down.val := rfl

end SHIGURE.Ariadne.FreeCells
