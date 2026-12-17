import Formal.SHIGURE.Part4.Ariadne.NetworkDualMinimal
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDualMinimal

/-! # The same quotient coordinates after splitting in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R
local notation "σ" => scalar R R

open Subdivision
open scoped Subdivision.Factor
local notation "G" => division x y
local notation "D" => layout repeated design
local notation "Q" => Factor.quotientLine G F σ design eligible

/-- Use the original one-dimensional coordinate after contraction. -/
def splitLine :=
  (Q).symm.trans (obstructionLine x y)

/-- In the subdivided system the demand still reads y-x. -/
theorem split_target :
    splitLine x y (Demand.demand F D (G).selection ((G).linear F σ)
      (((G).fixed_iff (diagram true x y) design.P).mpr (law true x y))) = y - x := by
  rw [← (G).quotient_demand F σ design eligible (law true x y)]
  exact (congrArg (obstructionLine x y) ((Q).symm_apply_apply _)).trans (projected_target x y)

/-- Neither candidate changes scale under subdivision. -/
theorem split_column (d : design.Candidate) (t : F) :
    splitLine x y (Demand.B F D (G).selection ((G).linear F σ)
      (candidate repeated design eligible d) ((line R R d.val.2.1).symm t)) = t := by
  rw [← (G).quotient_candidate F σ design eligible d ((line R R d.val.2.1).symm t)]
  exact (congrArg (obstructionLine x y) ((Q).symm_apply_apply _)).trans (projected_column x y d t)

/-- Minimality compares with all subsets on both sides of the subdivision. -/
theorem split_minimal (S : Set design.Candidate) :
    Minimal (fun U => Nonempty (Repair ((G).frame (diagram true x y)) D U))
      (scope repeated design eligible S) ↔
      Minimal (fun U => Nonempty (Repairs true x y U)) S :=
  (G).minimal_repair F σ design eligible (law true x y) finite_cells S

end SHIGURE.Ariadne.Network
