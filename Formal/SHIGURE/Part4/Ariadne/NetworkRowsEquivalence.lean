import Formal.SHIGURE.Part4.Ariadne.NetworkRowsTests

/-! # Complete recovery of the four coordinates in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (reflect : Bool) (x y : F) (S : Set design.Candidate)

/-- Read the four labels from the full table and reconstruct
all six entries with the two mandatory zeroes. -/
def tableAnswers :
    Rows (tables reflect x y) cells (fun _ => 0) design S ≃ Answers reflect x y S where
  toFun r := ⟨(r.val (loop .e), r.val (loop .a), r.val (loop .b), r.val (loop .c)), by
    have a := r.property.2.1
    have d := r.property.2.2
    rw [← all_values r.val r.property.1, forbidden] at a
    rw [← all_values r.val r.property.1, face_test] at d
    exact ⟨a.1, a.2, d⟩⟩
  invFun q := ⟨values q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2, by
    rcases q with ⟨⟨u,h,z,v⟩,m,n,f⟩
    exact ⟨values_fixed u h z v, (forbidden S u h z v).mpr ⟨m,n⟩,
      (face_test reflect x y u h z v).mpr f⟩⟩
  left_inv r := Subtype.ext (all_values r.val r.property.1)
  right_inv _ := rfl

/-- The complete solution set describes actual repairs of Definition
11.4 for all inputs and scopes, including when both sides are empty. -/
def answers : Repairs reflect x y S ≃ Answers reflect x y S :=
  (repairRows (ops reflect x y) (ops reflect x y) cells (fun _ => 0)
    (aligned reflect x y) design S).trans (tableAnswers reflect x y S)

/-- Recover every operation, on every argument, from one solution tuple. -/
theorem restore (q : Answers reflect x y S) (d : Edge (SingleObj Name)) (t : F) :
    (show F ≃ᵃ[F] F from ((answers reflect x y S).symm q).op d) t =
      corrected reflect x y q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 d t := by
  exact (row_restore (ops reflect x y) (ops reflect x y) cells (fun _ => 0)
    (aligned reflect x y) design S ((tableAnswers reflect x y S).symm q) d t).trans
      (add_comm _ _)

end SHIGURE.Ariadne.Network
