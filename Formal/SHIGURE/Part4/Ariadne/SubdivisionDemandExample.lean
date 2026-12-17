import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandQuotient
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePermissionExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.DemandExample

/-! # An always allowed loop with nonzero defect in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CellExample ReferenceExample Factor
universe o

/-- The nonidentity comparison survives subdivision as a nonzero
defect but the always allowed segments kill its class in the cokernel. -/
theorem split_demand (k : Type o) [Field k] (g : Multiplicative k) (hg : g ≠ 1) :
    let H := ReferenceExample.frame g
    let F := unitFactor H (loop true)
    (F.frame H).delta (.inl ()) ≠ 0 ∧
      Demand.demand k (layout (loop true) sample) F.selection (F.linear k (scalar_linear k))
        ((F.fixed_iff H sample.P).mpr (fixed_loop g)) = 0 := by
  intro H F
  constructor
  · rw [F.delta_eq]
    exact mt (delta_iff g ()).mp hg
  · have hz : Demand.demand k sample (ReferenceExample.selection (Multiplicative k))
        (scalar_linear k) (H := H) (fixed_loop g) = 0 := demand_always k g
    rw [← F.quotient_demand k (scalar_linear k) sample ((eligible true).mpr rfl)
      (H := H) (fixed_loop g), hz, map_zero]

end SHIGURE.Ariadne.Subdivision
