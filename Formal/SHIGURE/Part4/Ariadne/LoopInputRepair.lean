import Formal.SHIGURE.Part4.Ariadne.LoopInputDiff

/-! # Exactly one free correction before subdivision in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

variable (S : Set design.Candidate)

/-- Every repair uses the unique candidate. -/
theorem required (a : Repairs S) : b ∈ S := by
  let r := repairRows ops ops cells (fun _ => -1) aligned design S a
  by_contra h
  exact one_ne_zero (((face_iff r.val).mp r.property.2.2).symm.trans (r.property.2.1 b h))

/-- No repair is possible when the candidate is forbidden. -/
theorem empty : IsEmpty (Repairs ∅) := ⟨fun a => (required ∅ a).elim⟩

/-- Read the reflection correction, restoring the candidate shift one. -/
def freeRow (h : b ∈ S) : Rows (table ∘ ops) cells (fun _ => -1) design S ≃ F where
  toFun r := r.val (loop .a)
  invFun t := ⟨values t 1, fun _ h => h.elim, fun d hd =>
    (hd (by rw [candidate_only d]; exact h)).elim, (face_iff _).mpr rfl⟩
  left_inv r := by
    apply Subtype.ext
    change values (r.val (loop .a)) 1 = r.val
    exact (congrArg (values (r.val (loop .a)))
      ((face_iff _).mp r.property.2.2).symm).trans (values_read _)
  right_inv _ := rfl

/-- The three choices of h exhaust the actual repairs. -/
def answers (h : b ∈ S) : Repairs S ≃ F :=
  (repairRows ops ops cells (fun _ => -1) aligned design S).trans (freeRow S h)

/-- All original inputs see the prescribed reflection and candidate. -/
theorem restored (h : b ∈ S) (r t : F) :
    (show F ≃ᵃ[F] F from ((answers S h).symm r).op (loop .a)) t = -t + r ∧
    (show F ≃ᵃ[F] F from ((answers S h).symm r).op (loop .b)) t = t + 1 :=
  ⟨row_restore ops ops cells (fun _ => -1) aligned design S ((freeRow S h).symm r) (loop .a) t,
    row_restore ops ops cells (fun _ => -1) aligned design S ((freeRow S h).symm r) (loop .b) t⟩

end SHIGURE.Ariadne.DoubleLoop
