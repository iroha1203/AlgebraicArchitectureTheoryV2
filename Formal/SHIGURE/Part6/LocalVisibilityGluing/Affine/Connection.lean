import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Shared
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.System

/-! # Matching affine solutions in the computed parameter space

Proposition 20.26, equivalences between membership in (20.7) and the
equations solved on the parameters.

## Implementation notes

A local tuple is used only as an origin for the product. Neither
statement about the matching sets requires an actual global solution.
The surjectivity of the reconstruction map lets us pass from all
parameters to all tuples without assuming unique parameters.
-/

namespace SHIGURE.LocalVisibility.Affine.Data

open Matrix Smith
universe r i d
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {I : Type i} [Fintype I] [LinearOrder I]
variable {E : Type d} [Fintype E] [LinearOrder E] (D : Data R I E)
variable (s : Strategy R) {q : E → ℕ} (Q : ∀ d, Mat R (q d) (D.w d))
variable (a : ∀ i, D.F i)

/-- The actual comparison on the tuple reconstructed from a parameter. -/
theorem reconstruct_actual_iff (t : Fin (size (D.k s)) → R) :
    D.reconstruct s a t ∈ D.shared.actual D.F ↔
      D.differenceMatrix *ᵥ (D.packFamily a + D.generators s *ᵥ t) = 0 := by
  rw [actual_iff_zero, packFamily_reconstruct]

/-- The public comparison on the very same tuple. -/
theorem reconstruct_published_iff (t : Fin (size (D.k s)) → R) :
    D.reconstruct s a t ∈ D.shared.published D.F (D.u Q) ↔
      blocks D.w Q *ᵥ (D.differenceMatrix *ᵥ (D.packFamily a + D.generators s *ᵥ t)) = 0 := by
  rw [published_iff_zero, packFamily_reconstruct]

/-- The public equation can be inconsistent even if all patches are
individually consistent. This is exactly emptiness of the public match. -/
theorem solvePublic_none_iff_empty :
    solvePublic (D.packFamily a) (D.generators s) D.differenceMatrix (blocks D.w Q) s = none ↔
      D.shared.published D.F (D.u Q) = ∅ := by
  rw [solvePublic_none_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    obtain ⟨t, rfl⟩ := D.reconstruct_surjective s a x
    exact h ⟨t, (D.reconstruct_published_iff s Q a t).mp hx⟩
  · rintro h ⟨t, ht⟩
    exact h _ ((D.reconstruct_published_iff s Q a t).mpr ht)

/-- Proposition 20.26. Faithfulness is exactly the implication checked
by the parameter algorithm on the constructed matrices. -/
theorem faithful_iff_parameters :
    D.shared.Faithful D.F (D.u Q) ↔
      ∀ t, blocks D.w Q *ᵥ (D.differenceMatrix *ᵥ (D.packFamily a + D.generators s *ᵥ t)) = 0 →
        D.differenceMatrix *ᵥ (D.packFamily a + D.generators s *ᵥ t) = 0 := by
  rw [Shared.faithful_iff]
  constructor
  · intro h t ht
    exact (D.reconstruct_actual_iff s a t).mp (h _ ((D.reconstruct_published_iff s Q a t).mpr ht))
  · intro h x hx
    obtain ⟨t, rfl⟩ := D.reconstruct_surjective s a x
    exact (D.reconstruct_actual_iff s a t).mpr (h _ ((D.reconstruct_published_iff s Q a t).mp hx))

/-- Both tests after a successful public solve characterize the original
faithfulness property, including when the returned point fails gluing. -/
theorem faithful_iff_tests {t₀}
    (h : solvePublic (D.packFamily a) (D.generators s) D.differenceMatrix (blocks D.w Q) s =
      some t₀) :
    D.shared.Faithful D.F (D.u Q) ↔
      D.differenceMatrix *ᵥ (D.packFamily a + D.generators s *ᵥ t₀) = 0 ∧
        D.differenceMatrix * D.generators s *
          publicDirections (D.generators s) D.differenceMatrix (blocks D.w Q) s = 0 :=
  (D.faithful_iff_parameters s Q a).trans (all_actual_iff _ _ _ _ _ h)

end SHIGURE.LocalVisibility.Affine.Data
