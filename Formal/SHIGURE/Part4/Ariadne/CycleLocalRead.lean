import Formal.SHIGURE.Part4.Ariadne.CycleLocalData

/-! # The local comparison equation in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory Piece
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate) (i : Bool)
local notation "R" => ops T
local notation "D" => selection R R
local notation "U" => part i

/-- The only retained edge on this side. -/
def retained (i : Bool) : (part i).edges := ⟨if i then f else e,rfl⟩

/-- Every local edge equation can be checked on the retained edge. -/
theorem retained_only (d : (U).edges) : d = retained i := Subtype.ext d.property

/-- The correction at the only retained edge. -/
def offsetAt (a : Side T S i) : A :=
  label R R (retained i).val.2.1 (a.obj.solve.h.val (retained i))

/-- Read either vertex as a translation. -/
def readAt (v : LocalKernel.C0 emptyPart U D) (x : Vertex) : A :=
  label R R x (v.val ⟨x,trivial⟩)

/-- Formula for the local differential, including the reverse orientation. -/
theorem shift_at (v : LocalKernel.C0 emptyPart U D) :
    label R R (retained i).val.2.1 ((LocalKernel.d0 emptyPart U D v).val (retained i)) =
      if i then readAt T i v .s - T (readAt T i v .t)
      else readAt T i v .t - readAt T i v .s := by
  let w := extend (D).A (U).vertices v.val
  change label R R _ ((D).d0 w (retained i).val) = _
  rw [Selection.d0_edge, map_sub, edge]
  have hw (x : Vertex) : w x = v.val ⟨x,trivial⟩ := extend_mem (D).A v.val trivial
  rw [hw, hw]
  cases i <;> rfl

end SHIGURE.Ariadne.RoundTrip
