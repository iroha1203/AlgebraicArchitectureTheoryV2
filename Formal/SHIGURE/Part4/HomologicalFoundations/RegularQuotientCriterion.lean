import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientDrop
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientBase
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientParameter

/-! # Local presentation criterion for regularity (Lemma C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing S] [IsLocalRing S]

/-- Regularity of the quotient is equivalent to injectivity on the linear
parts of the relations. Remove linear equations one by one, so the case of
a presentation with no linear equations is the only rigidity step. -/
theorem regular_quotient_iff (f : R →+* S) (hf : Function.Surjective f)
    (h : ↑(Module.finrank (ResidueField R) (CotangentSpace R)) = ringKrullDim R) :
    ↑(Module.finrank (ResidueField S) (CotangentSpace S)) = ringKrullDim S ↔
      RingHom.ker f ⊓ maximalIdeal R ^ 2 = maximalIdeal R * RingHom.ker f := by
  letI := isNoetherianRing_of_surjective R S f hf
  generalize hc : Module.finrank (ResidueField R) (CotangentSpace R) = n
  induction n generalizing R with
  | zero =>
    have hm := isField_iff_maximalIdeal_eq.mp (finrank_cotangentSpace_eq_zero_iff.mp hc)
    exact regular_of_square_iff f hf h ((kernel_le_maximal f hf).trans (hm.trans_le bot_le))
  | succ n ih =>
    by_cases hs : RingHom.ker f ≤ maximalIdeal R ^ 2
    · exact regular_of_square_iff f hf h hs
    obtain ⟨x, hk, hn⟩ := SetLike.not_le_iff_exists.mp hs
    have hx := kernel_le_maximal f hf hk
    let I : Ideal R := Ideal.span {x}
    have hne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
    letI : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨hd', hc'⟩ := parameter_dimensions hx hn n (by rw [← hc]; exact h.symm) hc
    let g := Ideal.Quotient.lift I f ((Ideal.span_singleton_le_iff_mem _).mpr hk)
    have hg : Function.Surjective g := fun y => by
      obtain ⟨a, rfl⟩ := hf y
      exact ⟨Ideal.Quotient.mk I a, rfl⟩
    have he := ih g hg (by rw [hc', hd']) hc'
    exact he.trans (intersection_drop (Ideal.Quotient.mk I) g f
      Ideal.Quotient.mk_surjective hg rfl hx hn Ideal.mk_ker).symm

end SHIGURE.RationalPoint
