import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalAvoid
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalBasis
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalBounds
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalErase
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalPrime
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalStep

/-! # Regular local rings are domains (Lemma C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The dimension of a Noetherian local ring is at most the dimension
of its cotangent space over the residue field. -/
theorem dimension_le_cotangent :
    ringKrullDim R ≤ ↑(Module.finrank (ResidueField R) (CotangentSpace R)) := by
  rcases le_or_gt (ringKrullDim R) 0 with h | h
  · exact h.trans (Nat.cast_nonneg _)
  obtain ⟨x, hx, hn, _⟩ := exists_avoiding_parameter h
  obtain ⟨s, _, hs, hgen⟩ := generators_of_parameter hx hn
  exact (dimension_le_generators hgen).trans (Nat.cast_le.mpr hs)

/-- A lower bound on Krull dimension and the matching upper bound
on cotangent dimension suffice to establish the domain property. -/
theorem domain_of_dimension_bounds (n : ℕ)
    (hl : (n : WithBot ℕ∞) ≤ ringKrullDim R)
    (hu : Module.finrank (ResidueField R) (CotangentSpace R) ≤ n) : IsDomain R := by
  induction n generalizing R with
  | zero =>
    have h := finrank_cotangentSpace_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    exact h.isDomain
  | succ n ih =>
    rw [Nat.cast_succ] at hl
    have hd := WithBot.add_one_le_iff.mp hl
    obtain ⟨x, hx, hn, ha⟩ := exists_avoiding_parameter ((Nat.cast_nonneg n).trans_lt hd)
    obtain ⟨s, hxs, hcard, hs⟩ := generators_of_parameter hx hn
    let I : Ideal R := Ideal.span {x}
    have hne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
    letI : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨t, ht, hgen⟩ := erase_generator (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective hs hxs (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton x)))
    apply domain_of_prime_parameter hx ha
    apply (Ideal.Quotient.isDomain_iff_prime I).mp
    exact ih (dimension_after_parameter hl hx) ((cotangent_le_generators hgen).trans
      (Nat.le_of_succ_le_succ (ht.trans (hcard.trans hu))))

/-- The equality of dimensions used in Lemma C.2 implies the local ring
is an integral domain. -/
theorem domain_of_regular
    (h : ↑(Module.finrank (ResidueField R) (CotangentSpace R)) = ringKrullDim R) :
    IsDomain R := domain_of_dimension_bounds _ h.le le_rfl

end SHIGURE.RationalPoint
