import Formal.SHIGURE.Part4.Ariadne.NetworkRowsData

/-! # Two face equations and the exact support of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (reflect : Bool) (x y : F) (S : Set design.Candidate) (u h z v : F)

/-- Check both named candidate columns, even if one has zero value. -/
theorem forbidden :
    (∀ d : design.Candidate, d ∉ S → values u h z v d.val = 0) ↔
      (b ∉ S → z = 0) ∧ (c ∉ S → v = 0) := by
  refine ⟨fun a => ⟨a b, a c⟩, ?_⟩
  intro a d
  rcases candidates d with rfl | rfl
  · exact a.1
  · exact a.2

/-- Neither right side is corrected. -/
theorem values_fixed (d : Edge (SingleObj Name)) (hd : d ∈ design.P.edges) :
    values u h z v d = 0 := by
  rcases hd with hd | hd <;> rw [values,hd]

/-- The two scalar equations are equivalent to the full face
test on primitive operations, including its sign. -/
theorem face_test :
    edgeTest (tables reflect x y) cells (values u h z v) =
      -faceDefect (tables reflect x y) cells (fun _ => 0) ↔
      u + z = x ∧ (if reflect then u - z + v else u + 2 * h + z + v) = y := by
  rw [funext_iff]
  change (∀ i : Bool, _) ↔ _
  rw [Bool.forall_bool]
  simp only [Pi.neg_apply, first_d, second_d, (defect reflect x y).1, (defect reflect x y).2,
    neg_neg]

end SHIGURE.Ariadne.Network
