import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourClasses
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Edges
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Generators

/-! # The four rows of Example 21.18 on the reflected network

## Implementation notes

The four orders are those of the native groups at arbitrary x and y.
Even when the uncorrected inputs disagree, the first row uses the
cycle group, which is independent of the existence of an actual repair.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Four
open Quiver AffineTower Network
variable (x y : F)
local notation "T" => ops true x y
local notation "𝓡" => selection T T
local notation "lin" => scalar T T

/-- H¹ has order three in every proper scope and nine at full permission. -/
theorem classes :
    four b c (fun S => Nat.card (design.H1 S (diagram true x y))) = (3,3,3,9) := by
  rw [funext (class_card x y)]
  change counts true 0 0 = _
  rw [original_counts, sub_zero, if_pos rfl]

/-- The group orders give products 1·3·3 = 9, 1·3·1 = 3 and 1·1·1 = 1. -/
theorem order_table :
    four b c (fun S => orders design S (diagram true x y)) =
      ((1,3,3,9), (1,3,1,3), (1,3,1,3), (1,1,1,1)) := by
  letI : Finite (design.C1 𝓡 Set.univ) := finite_edges design T finite_cells Set.univ
  letI := fixed_vertex x y Set.univ
  exact fixed_orders design (diagram true x y) b c (classes x y)
    (four_values design T finite_cells b c distinct candidates (Nat.card_zmod 3))

/-- All four dimension rows of Example 21.18 with the residual decision rank. -/
theorem dimension_table :
    four b c (fun S => dimensions design S (diagram true x y) F lin) =
      ((0,1,1,2), (0,1,0,1), (0,1,0,1), (0,0,0,0)) := by
  letI : Finite (design.C1 𝓡 Set.univ) := finite_edges design T finite_cells Set.univ
  exact four_dimensions design (diagram true x y) lin b c (order_table x y)

/-- The full space of corrections has dimension four. -/
theorem full_dimension : Module.finrank F (Cochains x y Set.univ) = 4 := by
  apply dimension_of_order
  rw [Nat.card_congr (full x y).toEquiv]
  simp only [Quad, F, Nat.card_prod, Nat.card_zmod]
  rfl

/-- Two dimensions of repair classes in full scope. -/
theorem full_classes :
    Module.finrank F (Freeze.classes design (diagram true x y) F lin Set.univ) = 2 :=
  dimension_of_order (n := 2) (M := Freeze.classes design (diagram true x y) F lin Set.univ)
    (congrArg (fun r => r.2.2.2) (classes x y))

end SHIGURE.Ariadne.Conservation.Four
