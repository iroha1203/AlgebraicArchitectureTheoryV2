import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Periods
import Formal.SHIGURE.Part5.Diagnostics.PeriodPlaneSpan

/-! # Testing the period criterion on the diagnostic plane of Chapter 16 -/

noncomputable section
namespace SHIGURE.Query.Periods

open SHIGURE.Diagnostic.Period.Plane

variable (k : Type*) [Field k]

/-- The first period misses an actual nonzero obstruction in the plane. -/
theorem first_insufficient :
    ¬ Sufficient (readings (fun _ : Unit => first k)) (fun x => x = 0) := by
  letI := finite_X k 1
  exact fun h => first_not_spanning k ((sufficient_iff_span _).mp h)

/-- Reading both coordinates makes the same test sufficient. -/
theorem both_sufficient :
    Sufficient (readings (fun b : Bool => if b then second k else first k))
      (fun x => x = 0) := by
  letI := finite_X k 1
  exact (sufficient_iff_span _).mpr (both_spanning k)

end SHIGURE.Query.Periods
