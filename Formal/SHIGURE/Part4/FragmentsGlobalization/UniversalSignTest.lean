import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFreeIso

/-! # The signs of two consecutive entries in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Dyadic

namespace Test

/-- The relation class passes to the positive generator. -/
theorem generator (n : ℕ) : chainIso.hom.f 1 (classAt n) = e A n := by
  change conormalBasis.repr (classAt n) = _
  rw [← basis_apply,Module.Basis.repr_self]
  rfl

/-- At the origin the first column starts with minus one and plus two. -/
theorem signs :
    (show F ℤ from (chain ℤ).d 1 0 (e ℤ 0)) 0 = -1 ∧ (show F ℤ from (chain ℤ).d 1 0 (e ℤ 0)) 1 = 2 := by
  rw [chain_d]
  change (-(b ℤ (e ℤ 0))) 0 = -1 ∧ (-(b ℤ (e ℤ 0))) 1 = 2
  rw [relation]
  norm_num [e,Finsupp.single_apply]

end Test

end SHIGURE.Universal
