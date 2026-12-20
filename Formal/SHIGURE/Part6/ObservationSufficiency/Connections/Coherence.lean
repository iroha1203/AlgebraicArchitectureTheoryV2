import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Section
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Torsor

/-! # The composition obstruction in the kernel acting on solutions

## Implementation notes

A pointwise choice proves surjectivity, so it determines the group extension
used in §15.5. Compare the resulting left factor of the defect with the
difference defined by the right action. The two are conjugate, which matters
for noncommutative groups.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Lifts

open SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q]
  {r : G →* Q} {Γ : Subgroup G} {Δ : Subgroup Q}
  (h : Γ.map r ≤ Δ) (s : Choice r Γ Δ)

/-- The pointwise choice as a section of the Chapter 15 extension. -/
def asSection :
    (extension (restricted r Γ Δ h) (change_rightInverse h s).surjective).Section :=
  ⟨change s, change_rightInverse h s⟩

/-- Compose the two chosen changes first and then form the corresponding
solution over the visible composite. -/
def composite (x y : Δ) : Solution r Γ (x * y) :=
  (lifts r Γ (x * y)).symm ⟨change s x * change s y, by
    rw [Subgroup.coe_mul, map_mul]
    exact congrArg₂ (· * ·) (lifts r Γ x (s x)).property (lifts r Γ y (s y)).property⟩

/-- The defect in §15.5 is the conjugate of the difference in the right
torsor. In particular these formulas also agree on the test for the identity. -/
theorem defect_difference (x y : Δ) :
    (liftDefect (asSection h s) x y).val =
      change s (x * y) * (difference (s (x * y)) (composite s x y)).val *
        (change s (x * y))⁻¹ := by
  rw [difference_val, liftDefect_val]
  change change s x * change s y * (change s (x * y))⁻¹ =
    change s (x * y) * ((change s (x * y))⁻¹ * (change s x * change s y)) *
      (change s (x * y))⁻¹
  rw [mul_inv_cancel_left]

/-- The chosen solution over a composite equals the one made from the
two factors exactly when their defect is trivial, without normalization. -/
theorem defect_iff (x y : Δ) :
    liftDefect (asSection h s) x y = 1 ↔ s (x * y) = composite s x y := by
  rw [Subtype.ext_iff, liftDefect_val]
  change change s x * change s y * (change s (x * y))⁻¹ = 1 ↔ _
  rw [mul_inv_eq_one]
  constructor
  · intro H
    exact (lifts r Γ (x * y)).injective (Subtype.ext H.symm)
  · intro H
    exact (congrArg (fun z => (lifts r Γ (x * y) z).val) H).symm

/-- The extension criterion of §15.5 for the same pointwise choice.
The all-pairs condition also supplies the normalization at the identity. -/
theorem splitting_iff :
    Coherent s ↔
      ∃ t : (liftExtension r Γ Δ h (change_rightInverse h s).surjective).Splitting,
        ∀ δ, t δ = change s δ := by
  constructor
  · intro hs
    apply (liftDefect_iff (asSection h s) hs.one).mp
    intro x y
    apply (defect_iff h s x y).mpr
    exact (lifts r Γ (x * y)).injective (Subtype.ext (hs x y))
  · rintro ⟨t, ht⟩ x y
    rw [← ht, ← ht, ← ht, map_mul]

end SHIGURE.SolutionFamily.Lifts
