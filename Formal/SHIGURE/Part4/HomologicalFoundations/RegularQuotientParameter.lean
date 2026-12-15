import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalDomain

/-! # Removing a linear equation from a regular local ring (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A nonzero cotangent class drops dimension and embedding dimension
by one. This version retains both equalities for the next quotient. -/
theorem parameter_dimensions {x : R} (hx : x ∈ maximalIdeal R)
    (hn : x ∉ maximalIdeal R ^ 2) (n : ℕ)
    (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (hc : Module.finrank (ResidueField R) (CotangentSpace R) = n + 1)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    ringKrullDim (R ⧸ Ideal.span {x}) = n ∧
    Module.finrank (ResidueField (R ⧸ Ideal.span {x}))
      (CotangentSpace (R ⧸ Ideal.span {x})) = n := by
  obtain ⟨s, hxs, hcard, hs⟩ := generators_of_parameter hx hn
  obtain ⟨t, ht, hgen⟩ := erase_generator (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective hs hxs
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x)))
  have hu := (cotangent_le_generators hgen).trans
    (Nat.le_of_succ_le_succ (ht.trans (hcard.trans_eq hc)))
  rw [Nat.cast_succ] at hd
  have hl := dimension_after_parameter hd.ge hx
  refine ⟨le_antisymm (dimension_le_cotangent.trans (Nat.cast_le.mpr hu)) hl,
    le_antisymm hu ?_⟩
  exact_mod_cast hl.trans dimension_le_cotangent

end SHIGURE.RationalPoint
