import Formal.SHIGURE.Part6.RepairObservation.Conservation.Edges
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Generators
import Formal.SHIGURE.Part4.Ariadne.PathCountTable

/-! # Conservation on the two-edge path of Example 11.15

## Implementation notes

The class counts come from the actual path groupoids of Chapter 11.
They distinguish the full scope from two unattached scalar choices.
The complete absence of faces makes the last order one in every row.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Path
open Quiver AffineTower TwoStep

local notation "R" => selection ops ops
local notation "lin" => scalar ops ops

/-- The native cohomology orders for each of the four scopes. -/
theorem classes :
    four left right (fun S => Nat.card (design.H1 S diagram)) = (1,3,3,3) :=
  four_classes design diagram left right path_table.2 (by decide)

/-- The finite group rows, with products 9, 3, 3 and 1. -/
theorem order_table :
    four left right (fun S => orders design S diagram) =
      ((3,3,1,9), (3,1,1,3), (3,1,1,3), (1,1,1,1)) := by
  letI : Finite (design.C1 R Set.univ) := finite_edges design ops finite_cells Set.univ
  letI : IsEmpty cells.F := inferInstanceAs (IsEmpty Empty)
  exact no_faces_orders design diagram left right (p₀ := 3) (p₁ := 3) classes
    (four_values design ops finite_cells left right distinct candidates (Nat.card_zmod 3))

/-- Example 21.18 for the path, including both possible single-edge scopes. -/
theorem dimension_table :
    four left right (fun S => dimensions design S diagram F lin) =
      ((1,1,0,2), (1,0,0,1), (1,0,0,1), (0,0,0,0)) := by
  letI : Finite (design.C1 R Set.univ) := finite_edges design ops finite_cells Set.univ
  exact four_dimensions design diagram lin left right order_table

/-- The full path has exactly one dimension of repair classes. -/
theorem full_classes : Module.finrank F (Freeze.classes design diagram F lin Set.univ) = 1 :=
  dimension_of_order (n := 1) (M := Freeze.classes design diagram F lin Set.univ)
    (congrArg (fun r => r.2.2.2) classes)

end SHIGURE.Ariadne.Conservation.Path
