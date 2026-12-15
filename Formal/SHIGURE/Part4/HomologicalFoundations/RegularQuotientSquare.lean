import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientMap
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularLocalDomain

/-! # Cotangent dimension for quotients by ideals in the maximal ideal squared (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R S : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [CommRing S] [IsNoetherianRing S] [IsLocalRing S]

/-- In the case of Lemma C.2 where the relations have zero linear part,
lift generators of the maximal ideal through the local presentation.
Noetherianity allows Nakayama's lemma in both local rings. -/
theorem cotangent_le_of_square (f : R →+* S) (hf : Function.Surjective f)
    (hs : RingHom.ker f ≤ maximalIdeal R ^ 2) :
    Module.finrank (ResidueField R) (CotangentSpace R) ≤
      Module.finrank (ResidueField S) (CotangentSpace S) := by
  classical
  have hgen : ∃ s : Finset S, s.card ≤ Module.finrank (ResidueField S) (CotangentSpace S) ∧
      Ideal.span (s : Set S) = maximalIdeal S := by
    by_cases h : maximalIdeal S ≤ maximalIdeal S ^ 2
    · refine ⟨∅, by simp, ?_⟩
      rw [Finset.coe_empty, Ideal.span_empty, eq_comm]
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) (maximalIdeal S)
        (IsNoetherian.noetherian _)
      · rwa [smul_eq_mul, ← pow_two]
      · exact (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    obtain ⟨x, hx, hn⟩ := SetLike.not_le_iff_exists.mp h
    obtain ⟨s, _, hc, he⟩ := generators_of_parameter hx hn
    exact ⟨s, hc, he⟩
  obtain ⟨s, hc, he⟩ := hgen
  let t := s.image (Function.surjInv hf)
  have hm : (Ideal.span (t : Set R)).map f = maximalIdeal S := by
    have hi : Set.LeftInvOn f (Function.surjInv hf) (s : Set S) :=
      fun y _ => Function.surjInv_eq hf y
    dsimp only [t]
    rw [Ideal.map_span, Finset.coe_image, hi.image_image, he]
  have hsup : Ideal.span (t : Set R) ⊔ RingHom.ker f = maximalIdeal R := by
    rw [← Ideal.comap_map_of_surjective' f hf, hm, comap_maximal f hf]
  have ht : Ideal.span (t : Set R) = maximalIdeal R := by
    refine le_antisymm (le_sup_left.trans hsup.le) ?_
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    rw [smul_eq_mul, ← pow_two]
    exact hsup.ge.trans (sup_le_sup_left hs _)
  exact (cotangent_le_generators ht).trans (Finset.card_image_le.trans hc)

end SHIGURE.RationalPoint
