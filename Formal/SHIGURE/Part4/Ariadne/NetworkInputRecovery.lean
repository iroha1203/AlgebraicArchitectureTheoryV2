import Formal.SHIGURE.Part4.Ariadne.NetworkInputWords

/-! # Actual operations and changes of input in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (reflect : Bool) (x y u h z v : F)

local notation "R" => ops reflect x y

/-- The labels of the table give exactly the corrected operations
of the original tower before imposing the face tests. -/
theorem actual_corrected (d : Edge (SingleObj Name)) :
    (selection R R).adjusted (fun e => (label R R e.2.1).symm (values u h z v e)) d =
    corrected reflect x y u h z v d := by
  rw [Selection.adjusted, base, action_symm]
  rfl

/-- The four named coordinates are recovered even when the same
operation occurs twice in the second path. -/
theorem read_values :
    (values u h z v (loop .e), values u h z v (loop .a),
      values u h z v (loop .b), values u h z v (loop .c)) = (u,h,z,v) := rfl

/-- Every vector satisfying the fixed support has exactly these
coordinates. The two parameter edges have no additional label. -/
theorem all_values (a : Edge (SingleObj Name) → F) (ha : ∀ d ∈ design.P.edges, a d = 0) :
    values (a (loop .e)) (a (loop .a)) (a (loop .b)) (a (loop .c)) = a := by
  funext d
  rw [← loop_name d]
  cases name d
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (ha (loop .rx) (Or.inl rfl)).symm
  · exact (ha (loop .ry) (Or.inr rfl)).symm

/-- Over the actual field, the zero correction satisfies the second
face at zero input and fails there after changing y to one. -/
theorem change_input :
    let test := fun y : F => word (corrected true 0 y 0 0 0 0) (cells.left true) =
      word (corrected true 0 y 0 0 0 0) (cells.right true)
    test 0 ∧ ¬ test 1 := by
  intro test
  constructor
  · apply AffineEquiv.ext
    intro t
    rw [reflected_word, (inputs true 0 0 0 0 0 0 t).2]
    simp
  · intro eq
    have v := congrArg (fun g : F ≃ᵃ[F] F => g 0) eq
    change word (corrected true 0 1 0 0 0 0) (cells.left true) 0 =
      word (corrected true 0 1 0 0 0 0) (cells.right true) 0 at v
    rw [reflected_word, (inputs true 0 1 0 0 0 0 0).2] at v
    simp at v

end SHIGURE.Ariadne.Network
