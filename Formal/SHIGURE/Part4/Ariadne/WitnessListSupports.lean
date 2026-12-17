import Formal.SHIGURE.Part4.Ariadne.WitnessListTests

/-! # The computed family and its transversals in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.WitnessList
universe u v w t
variable {k : Type u} [Field k] {I : Type v} {A : I → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  {Q : Type t} [AddCommGroup Q] [Module k Q]
  (B : ∀ i, A i →ₗ[k] Q) (o : Q)
  [Fintype I] [DecidableEq I] [DecidableEq k] [∀ d, Fintype (A d)]
  [Fintype (Module.Dual k Q)]

/-- Theorem 11.8. The computed supports have precisely the witness
family as their image on the original candidate names. -/
theorem supports_eq (T : Set I) :
    (∃ U ∈ supports B o, (U : Set I) = T) ↔ T ∈ Transversal.witnesses B o := by
  constructor
  · rintro ⟨U, h, rfl⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
    exact ⟨f, (mem_vectors o f).mp hf, (mark_eq B f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, Finset.mem_image.mpr ⟨f, (mem_vectors o f).mpr hf, rfl⟩, mark_eq B f⟩

/-- Each finite test is equivalent to hitting all dual supports. -/
theorem mem_passing (S : Finset I) :
    S ∈ passing B o ↔ (S : Set I) ∈ Transversal.transversals (Transversal.witnesses B o) := by
  rw [passing, Finset.mem_filter, and_iff_right (mem_scopes S)]
  constructor
  · intro h T ht
    obtain ⟨U, hu, rfl⟩ := (supports_eq B o T).mpr ht
    obtain ⟨d, hd, hd'⟩ := h U hu
    exact ⟨d, hd, hd'⟩
  · intro h U hu
    obtain ⟨d, hd, hd'⟩ := h U ((supports_eq B o U).mp ⟨U, hu, rfl⟩)
    exact ⟨d, hd, hd'⟩

end SHIGURE.Ariadne.WitnessList
