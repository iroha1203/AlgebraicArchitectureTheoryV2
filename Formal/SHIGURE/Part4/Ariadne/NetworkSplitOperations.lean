import Formal.SHIGURE.Part4.Ariadne.NetworkSplitLabels

/-! # Both occurrences of the subdivided loop in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

open Subdivision CategoryTheory
variable (x y : F) (S : Set design.Candidate)
local notation "R" => ops true x y

/-- Both occurrences of a on the left side of the second law
are replaced by one and the same two-step path. -/
theorem repeated_path :
    (shape repeated cells).left (.inl true) =
      ((((Subdivision.word repeated (loop .c)).comp (pair repeated)).comp
        (Subdivision.word repeated (loop .b))).comp (pair repeated)).comp
          (Subdivision.word repeated (loop .e)) := by
  rw [← word_self]
  change ((((Path.nil.comp (Subdivision.word repeated (loop .c))).comp
    (Subdivision.word repeated repeated)).comp (Subdivision.word repeated (loop .b))).comp
    (Subdivision.word repeated repeated)).comp (Subdivision.word repeated (loop .e)) = _
  rw [Path.nil_comp]

/-- Direct evaluation of the two actual repaired arrows,
including their reference translations by one. -/
theorem pair_operations (a : Expanded x y S) (t : F) :
    (show F ≃ᵃ[F] F from a.op (first repeated)) t = t + 1 + alpha x y S a ∧
    (show F ≃ᵃ[F] F from a.op (second repeated)) t = -t + 1 + beta x y S a := by
  rw [← a.adjusted_coord]
  constructor
  · rw [Selection.adjusted, Factor.base_first]
    unfold division
    rw [mid_action R R repeated firstOp secondOp (factors x y)]
    change alpha x y S a + (1 + t) = _
    ac_rfl
  · rw [Selection.adjusted, Factor.base_second]
    change (show F ≃ᵃ[F] F from (division x y).right ≫
      (selection R R).act (x := p) (a.coord (second repeated))) t = _
    rw [action]
    change beta x y S a + (1 + -t) = _
    ac_rfl

/-- Contraction gives the claimed affine map at every argument. -/
theorem evaluate_pair (a : Expanded x y S) (t : F) :
    (show F ≃ᵃ[F] F from a.op (second repeated))
      ((show F ≃ᵃ[F] F from a.op (first repeated)) t) =
        -t + beta x y S a - alpha x y S a := by
  rw [(pair_operations x y S a t).1, (pair_operations x y S a _).2]
  abel

end SHIGURE.Ariadne.Network
