import Formal.SHIGURE.Part6.OccurrenceIdentity.FourOccurrences
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteCapacity

/-! # Executing the fiber calculation on Example 17.12

The observed block of d is the second block over zero. In the discrete
identification it is the third block there. Over one, c reuses code zero.
-/

namespace SHIGURE.Occurrence.FourOccurrences

open Point

/-- All four occurrences, in the order of the table in Example 17.12. -/
def table : List Point := [a, b, c, d]

/-- Compare the values of a concrete column to decide its kernel relation. -/
private def compareBy {Y : Type} [DecidableEq Y] (f : Point → Y) :
    DecidableRel (Setoid.ker f).r := fun x y => decEq (f x) (f y)

attribute [local instance] compareBy

/-- The two partitions to compare are the observation kernel and equality. -/
theorem computed_sizes :
    finiteCapacity table (initial .unit) (Setoid.ker (two .unit)) = 2 ∧
    finiteCapacity table (initial .unit) (Setoid.ker (id : Point → Point)) = 3 := by
  exact ⟨rfl, rfl⟩

/-- The finite computation for the sound partition reproduces the exact table of codes. -/
theorem computed_codes (x : Point) :
    fiberIndex table (initial .unit) (Setoid.ker (id : Point → Point)) x = (three .unit x).val := by
  cases x <;> rfl

end SHIGURE.Occurrence.FourOccurrences
