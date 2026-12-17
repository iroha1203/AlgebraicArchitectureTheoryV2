import Mathlib.Algebra.Field.ZMod
import Formal.SHIGURE.Part4.Ariadne.NetworkInputLayout
import Formal.SHIGURE.Part4.Ariadne.AffineLawRepair

/-! # Primitive affine operations for Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- The actual three-element field of the example. -/
abbrev F := ZMod 3

/-- Original and reference operations coincide. The true case
is the original reflection, the false case is the structural change. -/
def ops (reflect : Bool) (x y : F) (e : Edge (SingleObj Name)) : F ≃ᵃ[F] F :=
  match name e with
  | .rx => shift F x
  | .ry => shift F y
  | .a => if reflect then (LinearEquiv.neg F).toAffineEquiv else 1
  | _ => 1

variable (reflect : Bool) (x y : F)

/-- The linear parts of both composites agree with the fixed sides,
including when the repeated edge negates its input. -/
theorem aligned (i : cells.F) :
    (word (ops reflect x y) (cells.left i)).linear =
      (word (ops reflect x y) (cells.right i)).linear := by
  apply LinearEquiv.ext
  intro t
  change Bool at i
  cases i <;> cases reflect
  · rfl
  · rfl
  · rfl
  · exact neg_neg t

/-- The actual frame of Setting 11.1 with the two zero comparisons. -/
def diagram :=
  frame (ops reflect x y) (ops reflect x y) cells (fun _ => 0) (aligned reflect x y)

/-- The core reselection is the identity on every edge. -/
theorem unchanged (e : Edge (SingleObj Name)) :
    arrow ((selection (ops reflect x y) (ops reflect x y)).core e) = (1 : F ≃ₗ[F] F) := by
  rw [core]
  exact mul_inv_cancel (ops reflect x y e).linear

/-- Both specified comparisons really are identities. -/
theorem compare_id (i : cells.F) :
    arrow ((diagram reflect x y).compare i) = (1 : F ≃ᵃ[F] F) := by
  change shift F 0 = 1
  exact AffineEquiv.ext fun t => zero_add t

/-- Every fixed face condition holds. -/
theorem law : design.P.Fixed (diagram reflect x y) := fun _ h => h.elim

/-- All three-cell comparisons hold. -/
theorem coherent : (diagram reflect x y).Coherent := by
  intro i
  exact (show Empty from i).elim

end SHIGURE.Ariadne.Network
