import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicIso
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCohomology

/-! # Tests of the extension class in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open CategoryTheory CategoryTheory.Abelian DerivedCategory Pretriangulated
namespace ExtComparison

open CountableTower Protocol.Prefix
namespace Test

/-- The zero sequence yields the zero extension class. -/
theorem split : (Extension.short_exact (fun _ => 0)).extClass = 0 :=
  (class_eq _).symm.trans (map_zero _)

/-- The actual class of the alternating extension is nonzero. -/
theorem nonzero : (Extension.short_exact alternating).extClass ≠ 0 := by
  rw [← class_eq,ne_eq,zero_iff]
  exact alternating_class_ne_zero

/-- The alternating extension represents exactly the 2-adic value of (13.6). -/
theorem specified :
    Binary.cohomology (comparison.symm (Extension.short_exact alternating).extClass) =
      Binary.project (Binary.total alternating) := by
  rw [← comparison_apply,LinearEquiv.symm_apply_apply,Binary.cohomology_apply]

end Test

end ExtComparison

end SHIGURE.Dyadic
