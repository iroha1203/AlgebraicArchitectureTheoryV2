import Formal.SHIGURE.Part6.RepairObservation.Conservation.Edges
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Generators
import Formal.SHIGURE.Part4.Ariadne.CycleTableCounts

/-! # Conservation on the shear cycle of Example 11.16

## Implementation notes

Each named edge now carries a whole plane. Reading the class table
uses the shear action, retaining the nontrivial automorphisms in the
original groupoid throughout.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Shear
open Quiver AffineTower RoundTrip

local notation "R" => selection (ops shear) (ops shear)
local notation "lin" => scalar (ops shear) (ops shear)

/-- The actual scoped class groups have orders 1, 3, 3 and 3. -/
theorem classes :
    four left right (fun S => Nat.card (design.H1 S (diagram shear))) = (1,3,3,3) :=
  four_classes design (diagram shear) left right cycle_table.2.1 (by decide)

/-- Orders for the shear, including the two possible single-edge choices. -/
theorem order_table :
    four left right (fun S => orders design S (diagram shear)) =
      ((27,3,1,81), (9,1,1,9), (9,1,1,9), (1,1,1,1)) := by
  letI : Finite (design.C1 R Set.univ) := finite_edges design (ops shear) finite_cells Set.univ
  letI : IsEmpty cells.F := inferInstanceAs (IsEmpty Empty)
  exact no_faces_orders design (diagram shear) left right (p₀ := 27) (p₁ := 9) classes
    (four_values design (ops shear) finite_cells left right distinct candidates plane_card)

/-- Example 21.18 for the shear, with one summand for each lost scalar. -/
theorem dimension_table :
    four left right (fun S => dimensions design S (diagram shear) F lin) =
      ((3,1,0,4), (2,0,0,2), (2,0,0,2), (0,0,0,0)) := by
  letI : Finite (design.C1 R Set.univ) := finite_edges design (ops shear) finite_cells Set.univ
  exact four_dimensions design (diagram shear) lin left right order_table

/-- Only one dimension of degree-one classes survives in the full scope. -/
theorem full_classes :
    Module.finrank F (Freeze.classes design (diagram shear) F lin Set.univ) = 1 :=
  dimension_of_order (n := 1) (M := Freeze.classes design (diagram shear) F lin Set.univ)
    (congrArg (fun r => r.2.2.2) classes)

end SHIGURE.Ariadne.Conservation.Shear
