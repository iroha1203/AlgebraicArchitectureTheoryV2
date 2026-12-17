import Formal.SHIGURE.Part4.Ariadne.CycleLocalRead

/-! # Solving the comparison condition on one edge of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory Piece
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate) (i : Bool)
local notation "R" => ops T
local notation "D" => selection R R
local notation "U" => part i

/-- The required translation at s, given the one at t. -/
def sourceShift (a b : Side T S i) (t : A) : A :=
  if i then T t + (offsetAt T S i b - offsetAt T S i a)
  else t - (offsetAt T S i b - offsetAt T S i a)

/-- The actual local comparison requires exactly this value at s. -/
theorem target_iff (a b : Side T S i) (v : LocalKernel.C0 emptyPart U D) :
    b.obj.solve.h = a.obj.solve.h + LocalKernel.d0 emptyPart U D v ↔
    readAt T i v .s = sourceShift T S i a b (readAt T i v .t) := by
  have inj : Function.Injective (fun w : LocalKernel.C1 emptyPart U D =>
      label R R (retained i).val.2.1 (w.val (retained i))) := by
    intro w z h
    apply Subtype.ext
    funext d
    rw [retained_only i d]
    exact (label R R _).injective h
  rw [← inj.eq_iff]
  change offsetAt T S i b = label R R _ (a.obj.solve.h.val (retained i) +
    (LocalKernel.d0 emptyPart U D v).val (retained i)) ↔ _
  rw [map_add, shift_at]
  change offsetAt T S i b = offsetAt T S i a + _ ↔ _
  unfold sourceShift
  split <;> constructor <;> intro h <;> rw [h] <;> abel

/-- Assemble the two required values on the actual local vertex set. -/
def endpoints (s t : A) : LocalKernel.C0 emptyPart U D :=
  ⟨fun x => (label R R x.val).symm (labels s t x.val),
    (mem_relative (D).A emptyPart.vertices _).mpr (fun _ h => h.elim)⟩

end SHIGURE.Ariadne.RoundTrip
