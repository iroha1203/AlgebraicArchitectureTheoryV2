import Formal.SHIGURE.Part4.Ariadne.PathScopeInput

/-! # Actual path repairs and both shifts in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

variable (S : Set design.Candidate)

/-- With no faces, only the two permission checks remain. -/
def pairRows : Rows (table ∘ ops) cells (fun _ => 0) design S ≃ Pairs S where
  toFun r := ⟨(r.val e1,r.val e2), r.property.2.1 left, r.property.2.1 right⟩
  invFun a := ⟨values a.val.1 a.val.2, fun _ h => h.elim, by
    intro d
    rcases candidates d with rfl | rfl
    · exact a.property.1
    · exact a.property.2, funext fun i => i.elim⟩
  left_inv r := Subtype.ext (values_read _)
  right_inv _ := rfl

/-- Read and restore the two actual affine operations in every scope. -/
def pairs : Repairs S ≃ Pairs S :=
  (repairRows ops ops cells (fun _ => 0) aligned design S).trans (pairRows S)

/-- On either named edge we recover the actual translation on each input. -/
theorem pair_apply (a : Pairs S) (d : Edge Vertex) (t : F) :
    (show F ≃ᵃ[F] F from ((pairs S).symm a).op d) t =
      t + values a.val.1 a.val.2 d :=
  row_restore ops ops cells (fun _ => 0) aligned design S ((pairRows S).symm a) d t

/-- The empty permission set admits a repair by the identity translations. -/
def baseRepair : Repairs ∅ := (pairs ∅).symm basePair

/-- A nonzero shift of the first operation cannot pass at empty scope. -/
theorem first_frozen (a : Repairs ∅) : (pairs ∅ a).val.1 ≠ 1 := by
  rw [(pairs ∅ a).property.1 (by simp)]
  exact zero_ne_one

end SHIGURE.Ariadne.TwoStep
