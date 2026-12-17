import Formal.SHIGURE.Part4.Ariadne.ParallelInputLayout
import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery

/-! # The two prescribed shifts and the comparison cells of Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

/-- Specify the common entry and the two independent side entries. -/
def values (u : F) (v : Bool → F) (d : Edge Vertex) : F :=
  match d with
  | ⟨_,_,Link.e⟩ => u
  | ⟨_,_,Link.side i⟩ => v i

/-- Every correction is completely determined by the three entries. -/
theorem values_read (r : Edge Vertex → F) :
    values (r e) (fun i => r (side i)) = r := by
  funext d
  rcases edges d with rfl | ⟨i,rfl⟩ <;> rfl

/-- Assign the pair in the order of Example 11.18. -/
def inputs (x y : F) : Bool → F
  | false => x
  | true => y

/-- The false and true faces read b₁ and b₂ respectively. -/
theorem all_inputs (v : Bool → F) : inputs (v false) (v true) = v :=
  funext fun i => by cases i <;> rfl

variable (v : Bool → F)

/-- Identity on e and the prescribed translations on a and b. -/
def ops (d : Edge Vertex) : F ≃ᵃ[F] F := shift F (values 0 v d)

/-- Both sides have identity linear part. -/
theorem aligned (i : cells.F) :
    (word (ops v) (cells.left i)).linear = (word (ops v) (cells.right i)).linear := rfl

/-- Both specified comparisons are identity translations. -/
def diagram := frame (ops v) (ops v) cells (fun _ => 0) (aligned v)

/-- Read both specified arrows as actual identities. -/
theorem compare_id (i : cells.F) : arrow ((diagram v).compare i) = (1 : F ≃ᵃ[F] F) :=
  AffineEquiv.ext fun t => zero_add t

/-- Neither face is fixed. -/
theorem law : fixed.Fixed (diagram v) := fun _ h => h.elim

/-- No triple identification remains to verify. -/
theorem coherent : (diagram v).Coherent := fun i => (show Empty from i).elim

end SHIGURE.Ariadne.ParallelEdges
