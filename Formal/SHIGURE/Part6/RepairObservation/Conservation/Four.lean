import Formal.SHIGURE.Part6.RepairObservation.Conservation.Examples
import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourOrders
import Formal.SHIGURE.Part6.RepairObservation.Conservation.ShearOrders
import Formal.SHIGURE.Part6.RepairObservation.Conservation.PathOrders

/-! # All four scopes with optimal decision counts in Example 21.18

## Implementation notes

The third entry is the optimal worst-case length of an adaptive
decision procedure with the full scalar menu. Each calculation
uses the original edge group and the full differential image.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open AffineTower

namespace Four
open Network
variable (x y : F)
local notation "T" => ops true x y

/-- The reflected network. Only the empty scope requires an observation. -/
theorem cost_table :
    four b c (fun S => row design S (diagram true x y) F (scalar T T)) =
      ((0,1,1,2), (0,1,0,1), (0,1,0,1), (0,0,0,0)) := by
  letI := finite_edges design T finite_cells Set.univ
  exact rows design (diagram true x y) F (scalar T T) b c (dimension_table x y)

/-- The optimal count with both candidates frozen and all linear forms available. -/
theorem empty_cost : decisionCount design ∅ F (scalar T T) = 1 :=
  congrArg (fun r => r.1.2.2.1) (cost_table x y)

end Four

namespace Path
open TwoStep

/-- The two-edge path. The parameter and class losses account for the entire sum. -/
theorem cost_table :
    four left right (fun S => row design S diagram F (scalar ops ops)) =
      ((1,1,0,2), (1,0,0,1), (1,0,0,1), (0,0,0,0)) := by
  letI := finite_edges design ops finite_cells Set.univ
  exact rows design diagram F (scalar ops ops) left right dimension_table

end Path

namespace Shear
open RoundTrip
local notation "T" => ops shear

/-- The shear. A frozen edge costs one plane of parameters in the single-edge scopes. -/
theorem cost_table :
    four left right (fun S => row design S (diagram shear) F (scalar T T)) =
      ((3,1,0,4), (2,0,0,2), (2,0,0,2), (0,0,0,0)) := by
  letI := finite_edges design T finite_cells Set.univ
  exact rows design (diagram shear) F (scalar T T) left right dimension_table

end Shear
end SHIGURE.Ariadne.Conservation
