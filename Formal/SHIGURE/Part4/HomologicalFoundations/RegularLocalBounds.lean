import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Regular

/-! # Bounds from generators of the maximal ideal (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- Krull's height theorem bounds dimension by the number of generators. -/
theorem dimension_le_generators {s : Finset R}
    (hs : Ideal.span (s : Set R) = maximalIdeal R) : ringKrullDim R ≤ s.card := by
  have h : (maximalIdeal R).height ≤ (s.card : ℕ∞) := by
    apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
    rw [hs, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h

/-- The residue classes of generators span the cotangent space. -/
theorem cotangent_le_generators {s : Finset R}
    (hs : Ideal.span (s : Set R) = maximalIdeal R) :
    Module.finrank (ResidueField R) (CotangentSpace R) ≤ s.card := by
  let f : s → maximalIdeal R := fun i => ⟨i, hs ▸ Ideal.subset_span i.2⟩
  have h : Submodule.span R (Set.range f) = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal R))
    rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
    change Submodule.span R (Set.range (fun i : s => (i : R))) = _
    rw [show Set.range (fun i : s => (i : R)) = (s : Set R) by ext; simp]
    exact hs
  have hspan := CotangentSpace.span_image_eq_top_iff.mpr h
  rw [← Set.range_comp] at hspan
  simpa using finrank_le_of_span_eq_top hspan

end SHIGURE.RationalPoint
