import Formal.SHIGURE.Part6.RepairObservation.Linear.Equation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Ranks of restricted outputs in (21.13)

## Implementation notes

Use the same ambient subspaces for the hidden inputs and the image of
the correction map as in the two kernel tests. Rank and nullity on a
subspace can then be expressed using an intersection in its parent space.
One more application to the quotient projection separates the contribution
of the allowed corrections from that of the decision.
-/

namespace SHIGURE.Correction

open Module LinearMap

variable {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Y] [Module k Y]

/-- Rank and nullity on the subspace of hidden inputs, computed in the
original input and output spaces of Theorem 21.15. -/
theorem finrank_image_add_kernel (N : Submodule k V) [FiniteDimensional k N]
    (B : V →ₗ[k] Y) :
    finrank k (N.map B) + finrank k ↥(N ⊓ B.ker) = finrank k N := by
  have h := (B.comp N.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

/-- The dimension of a sum of two images splits into the dimension
of the first one and that of the second modulo the first one. -/
theorem finrank_sup_image (S U : Submodule k Y)
    [FiniteDimensional k S] [FiniteDimensional k U] :
    finrank k ↥(S ⊔ U) = finrank k S + finrank k (U.map S.mkQ) := by
  have h := finrank_image_add_kernel U S.mkQ
  rw [Submodule.ker_mkQ, inf_comm] at h
  have add := Submodule.finrank_sup_add_finrank_inf_eq S U
  omega

variable {H : Type*} [AddCommGroup H] [Module k H] (E : Correction k V H Y)

/-- The extra term in the rank of the decision block, after projecting
to the prior rows in Theorem 21.12, is precisely the first rank in
(21.13) plus the rank of the correction operator. -/
theorem finrank_sup_direction [FiniteDimensional k H]
    (N : Submodule k V) [FiniteDimensional k N] :
    finrank k ↥(E.D.range ⊔ N.map E.B) =
      finrank k E.D.range + finrank k (E.direction.comp N.subtype).range := by
  rw [finrank_sup_image, range_comp, Submodule.range_subtype, ← Submodule.map_comp]
  rfl

end SHIGURE.Correction
