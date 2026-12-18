import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalProjectionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalExact

/-! # Detecting a nonzero conormal coefficient in the sheaf quotient -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t


namespace Test

/-- In (12.6) the nonzero kernel element comes from a unique nonzero coefficient. -/
theorem nonzero_class :
    ∃! y : ((two.generated ⊥).conormal ⊥).val.obj point,
      y ≠ 0 ∧ ((two.generated ⊥).iota ⊥ (local_bot _) (local_bot _)).app point y =
        infinitesimal := by
  obtain ⟨y,e⟩ := ((two.generated ⊥).image_iff ⊥ (local_bot _) (local_bot _) _).mp in_kernel
  refine ⟨y,⟨?_,e⟩,fun z hz =>
    (two.generated ⊥).iota_injective ⊥ (local_bot _) (local_bot _) point (hz.2.trans e.symm)⟩
  intro h
  apply nilpotent.1
  rw [← e,h,map_zero]

end Test

end SHIGURE.Conormal
