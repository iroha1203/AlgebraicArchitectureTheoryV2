import Formal.SHIGURE.Part4.Ariadne.ParallelRepairData

/-! # Actual global repairs of the parallel edges in Example 11.18

## Implementation notes

The two faces test the same entry of a row in Theorem 11.13. Its inverse
reconstructs the actual operations and lifts, so uniqueness can be checked
on those operations without choosing an origin in a possibly empty groupoid.
-/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

variable (v : Bool → F)
local notation "R" => ops v

/-- The groupoid of Definition 11.4 at the only scope of Example 11.18. -/
abbrev Repairs := Repair (diagram v) design ∅

/-- Each face forces the correction of the same edge in any global repair. -/
theorem repair_shift (A : Repairs v) (i : Bool) :
    label R R Vertex.t (A.coord e) = v i := by
  let r := repairRows R R cells (fun _ => 0) (aligned v) design ∅ A
  have h := congrFun r.property.2.2 i
  rw [relative_d v r.val r.property.1 i, Pi.neg_apply, defect, neg_neg] at h
  exact h

/-- Example 11.18. When the two shifts agree, restore the lifts and
operations from the row supported on the always permitted edge. -/
def globalRepair (h : v false = v true) : Repairs v := by
  refine (repairRows R R cells (fun _ => 0) (aligned v) design ∅).symm
    ⟨values (v false) 0, (diagonal v (v false)).1, fun d _ => d.property.elim, ?_⟩
  funext i
  rw [(diagonal v (v false)).2 i, Pi.neg_apply, defect, neg_neg]
  change Bool at i
  cases i
  · rfl
  · exact h

/-- Example 11.18. The two fixed translations agree exactly at the
inputs for which a global repair exists. -/
theorem solvable : Nonempty (Repairs v) ↔ v false = v true := by
  constructor
  · rintro ⟨A⟩
    exact (repair_shift v A false).symm.trans (repair_shift v A true)
  · exact fun h => ⟨globalRepair v h⟩

/-- Example 11.18. All three actual operations act by the common
translation on every argument, including the two fixed operations. -/
theorem global_operation (A : Repairs v) (d : Edge Vertex) (x : F) :
    (show F ≃ᵃ[F] F from A.op d) x = v false + x := by
  rcases edges d with rfl | ⟨i,rfl⟩
  · rw [repair_apply R R cells (fun _ => 0) (aligned v) A, ← evaluate]
    change 0 + x + label R R Vertex.t (A.coord e) = _
    rw [zero_add, repair_shift v A false, add_comm]
  · rw [A.fixed _ ⟨i,rfl⟩, base R R]
    change v i + x = _
    exact congrArg (· + x) ((repair_shift v A i).symm.trans (repair_shift v A false))

/-- Equality on operations determines all the chosen lifts in Definition 11.4. -/
theorem repairs_subsingleton : Subsingleton (Repairs v) := by
  constructor
  intro A B
  apply Repair.ext
  funext d
  change (show F ≃ᵃ[F] F from A.op d) = (show F ≃ᵃ[F] F from B.op d)
  exact AffineEquiv.ext fun x =>
    (global_operation v A d x).trans (global_operation v B d x).symm

end SHIGURE.Ariadne.ParallelEdges
