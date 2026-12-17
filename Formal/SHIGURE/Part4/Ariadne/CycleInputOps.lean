import Formal.SHIGURE.Part4.Ariadne.CycleInputLayout
import Formal.SHIGURE.Part4.Ariadne.CycleInputShear
import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery

/-! # The actual affine cycle of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

variable (T : A ≃ₗ[F] A)

/-- The same identity outward operation for both choices of T. -/
def ops (d : Edge Vertex) : A ≃ᵃ[F] A :=
  match d.1 with
  | .s => 1
  | .t => T.toAffineEquiv

/-- The cycle has no face on which to check linear alignment. -/
theorem aligned (i : cells.F) :
    (word (ops T) (cells.left i)).linear = (word (ops T) (cells.right i)).linear := i.elim

/-- The actual frame before any corrections. -/
def diagram := frame (ops T) (ops T) cells (fun _ => 0) (aligned T)

/-- Actual repairs in the given scope. -/
abbrev Repairs (S : Set design.Candidate) := Repair (diagram T) design S

/-- Exactly the two candidate shifts with the specified permissions. -/
abbrev Pairs (S : Set design.Candidate) :=
  {z : A × A // (left ∉ S → z.1 = 0) ∧ (right ∉ S → z.2 = 0)}

/-- Assign one translation to each primitive edge. -/
def values (u v : A) (d : Edge Vertex) : A :=
  match d.1 with
  | .s => u
  | .t => v

/-- Each of the two translations is retained independently. -/
theorem values_read (a : Edge Vertex → A) : values (a e) (a f) = a := by
  funext d
  rcases edges d with rfl | rfl <;> rfl

/-- No equation restricts the allowed pairs. -/
theorem edge_zero (a : Edge Vertex → A) :
    edgeTest (table ∘ ops T) cells a = 0 := funext fun i => i.elim

end SHIGURE.Ariadne.RoundTrip
