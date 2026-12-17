import Formal.SHIGURE.Part4.Ariadne.NetworkInputRecovery
import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery

/-! # Evaluating both relative differentials in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (reflect : Bool) (x y u h z v : F)

/-- Use the input tables from the actual affine tower. -/
def tables := table ∘ ops reflect x y

/-- The two signed components of the defect are independent
of the choice made at the repeated edge. -/
theorem defect :
    faceDefect (tables reflect x y) cells (fun _ => 0) false = -x ∧
    faceDefect (tables reflect x y) cells (fun _ => 0) true = -y := by
  cases reflect
  · change 0 + 0 - (x + 0) = -x ∧ 0 + 0 - (y + 0) = -y
    simp
  · change 0 + 0 - (x + 0) = -x ∧ 0 + -(-0) - (y + 0) = -y
    simp

/-- The fixed vertex forces the domain of the relative degree
zero differential to be trivial. -/
theorem degree_zero (a : SingleObj Name → F) (ha : ∀ i ∈ design.P.vertices, a i = 0) :
    a = 0 ∧ vertexTest (tables reflect x y) a = 0 := by
  have eq : a = 0 := funext fun i => ha i trivial
  refine ⟨eq, ?_⟩
  subst a
  funext d
  change 0 - (tables reflect x y d 0 - tables reflect x y d 0) = 0
  rw [sub_self, sub_zero]

/-- Degree one, evaluated in the first face. -/
theorem first_d :
    edgeTest (tables reflect x y) cells (values u h z v) false = u + z := by
  change 0 - 0 + z - 0 + u - (x + 0 - (x + 0) + 0) = _
  abel

/-- Degree one on the reflected and straight words, respectively. -/
theorem second_d :
    edgeTest (tables reflect x y) cells (values u h z v) true =
      if reflect then u - z + v else u + 2 * h + z + v := by
  cases reflect
  · change 0 - 0 + v - 0 + h - 0 + z - 0 + h - 0 + u -
      (y + 0 - (y + 0) + 0) = u + 2 * h + z + v
    rw [two_mul]
    abel
  · change -(-(0 - 0 + v) - -0 + h - 0 + z) - -0 + h - 0 + u -
      (y + 0 - (y + 0) + 0) = u - z + v
    abel

end SHIGURE.Ariadne.Network
