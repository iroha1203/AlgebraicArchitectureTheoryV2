import Formal.SHIGURE.Part4.Ariadne.LoopDivideRead

/-! # The actual subdivided word in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open Subdivision CategoryTheory

/-- The same two segments replace both occurrences of the reflection. -/
theorem repeated_path :
    (shape repeated cells).left (.inl ()) =
      ((pair repeated).comp (pair repeated)).comp (Subdivision.word repeated (loop .b)) := by
  rw [← word_self]
  change ((Path.nil.comp (Subdivision.word repeated repeated)).comp
    (Subdivision.word repeated repeated)).comp (Subdivision.word repeated (loop .b)) = _
  rw [Path.nil_comp]

/-- Read both translations on the original affine space, including the shifts by one. -/
theorem pair_operations (S : Set design.Candidate) (a : Expanded S) (t : F) :
    (show F ≃ᵃ[F] F from a.op (first repeated)) t = t + 1 + (triple a.coord).1 ∧
    (show F ≃ᵃ[F] F from a.op (second repeated)) t = -t + 1 + (triple a.coord).2.1 := by
  rw [← a.adjusted_coord]
  constructor
  · rw [Selection.adjusted, Factor.base_first]
    unfold division
    rw [mid_action ops ops repeated firstOp secondOp factors]
    change (triple a.coord).1 + (1 + t) = _
    ac_rfl
  · rw [Selection.adjusted, Factor.base_second]
    change (show F ≃ᵃ[F] F from division.right ≫
      (selection ops ops).act (x := p) (a.coord (second repeated))) t = _
    rw [action]
    change (triple a.coord).2.1 + (1 + -t) = _
    ac_rfl

end SHIGURE.Ariadne.DoubleLoop
