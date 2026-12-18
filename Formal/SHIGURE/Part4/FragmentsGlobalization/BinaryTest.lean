import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCohomology

/-! # Two constant coefficients and the alternating obstruction -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

open Protocol.Prefix CountableTower
namespace Test

/-- The constant sequence one has integral sum minus one. -/
theorem ones : total (fun _ => 1) = -1 := by
  simpa using initial (fun _ => 1) (fun _ => -1) (fun n => by norm_num)

/-- Its class vanishes in the global complex. -/
theorem trivial : classMap (fun _ => 1) = 0 := by
  apply cohomology.injective
  rw [cohomology_apply,map_zero,project_zero]
  exact ⟨-1, by simpa using ones⟩

/-- Alternation produces a nonzero obstruction in that same complex. -/
theorem obstruction : cohomology (classMap alternating) ≠ 0 := by
  rw [cohomology_apply]
  exact nonzero

end Test

end SHIGURE.Binary
