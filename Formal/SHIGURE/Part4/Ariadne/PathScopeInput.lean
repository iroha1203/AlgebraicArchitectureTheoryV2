import Formal.SHIGURE.Part4.Ariadne.PathScopeLayout
import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery

/-! # Two identity references on the path of Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

/-- The original and reference operation at each of the two names. -/
def ops (_ : Edge Vertex) : F ≃ᵃ[F] F := 1

/-- The two-edge path has no comparison to align. -/
theorem aligned (i : cells.F) :
    (word ops (cells.left i)).linear = (word ops (cells.right i)).linear := i.elim

/-- Both operations use the full affine tower. -/
def diagram := frame ops ops cells (fun _ => 0) aligned

/-- All actual repairs, including the prescribed endpoints. -/
abbrev Repairs (S : Set design.Candidate) := Repair diagram design S

/-- Record both candidate values even when a permission is missing. -/
abbrev Pairs (S : Set design.Candidate) :=
  {z : F × F // (left ∉ S → z.1 = 0) ∧ (right ∉ S → z.2 = 0)}

/-- Tabulate two corrections by their typed source vertices. -/
def values (u v : F) (d : Edge Vertex) : F :=
  match d.1 with
  | .p => u
  | _ => v

/-- The two evaluations determine every input. -/
theorem values_read (a : Edge Vertex → F) : values (a e1) (a e2) = a := by
  funext d
  rcases edges d with rfl | rfl <;> rfl

/-- With no faces the entire degree one differential is zero. -/
theorem edge_zero (a : Edge Vertex → F) :
    edgeTest (table ∘ ops) cells a = 0 := funext fun i => i.elim

/-- In particular the formal zero correction works with no permissions. -/
def basePair : Pairs ∅ := ⟨(0,0), fun _ => rfl, fun _ => rfl⟩

end SHIGURE.Ariadne.TwoStep
