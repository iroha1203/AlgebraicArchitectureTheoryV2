import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientSquare
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalAffine

/-! # Quotients with no linear equations (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

/-- In the absence of linear equations, a regular quotient of a regular
local ring has the full dimension and so every equation vanishes. -/
theorem regular_of_square_iff (f : R →+* S) (hf : Function.Surjective f)
    (h : ↑(Module.finrank (ResidueField R) (CotangentSpace R)) = ringKrullDim R)
    (hs : RingHom.ker f ≤ maximalIdeal R ^ 2) :
    ↑(Module.finrank (ResidueField S) (CotangentSpace S)) = ringKrullDim S ↔
      RingHom.ker f ⊓ maximalIdeal R ^ 2 = maximalIdeal R * RingHom.ker f := by
  rw [inf_eq_left.mpr hs]
  constructor
  · intro hr
    have hdim : ringKrullDim S = ringKrullDim R := by
      refine le_antisymm (ringKrullDim_le_of_surjective f hf) ?_
      rw [← h, ← hr]
      exact Nat.cast_le.mpr (cotangent_le_of_square f hf hs)
    rw [(RingHom.injective_iff_ker_eq_bot f).mp (injective_of_regular f hf h hdim), Ideal.mul_bot]
  · intro he
    have hk := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (maximalIdeal R) (RingHom.ker f) (IsNoetherian.noetherian _) he.le
      (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    let e := RingEquiv.ofBijective f ⟨(RingHom.injective_iff_ker_eq_bot f).mpr hk, hf⟩
    have hi : RingHom.ker e.symm.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp e.symm.injective
    apply le_antisymm _ dimension_le_cotangent
    rw [ringKrullDim_eq_of_ringEquiv e.symm, ← h]
    exact Nat.cast_le.mpr
      (cotangent_le_of_square e.symm.toRingHom e.symm.surjective (hi.trans_le bot_le))

end SHIGURE.RationalPoint
