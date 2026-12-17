import Formal.SHIGURE.Part4.Ariadne.PinFrameDefect
import Formal.SHIGURE.Part4.Ariadne.AffineLawFixed

/-! # Inherited face laws in the point environment of Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

/-- Proposition 11.10. Reading the actual defect in the common vector space
recovers the original label on every inherited face, for any choice of pins. -/
theorem old_defect (f : K.F) :
    label (source D L) (reference D R v) ((shape D).tgt (Sum.inl f))
      ((environment D L R c v align).delta (Sum.inl f)) =
        label L R (K.tgt f) ((frame L R K c align).delta f) := by
  rw [delta, delta]
  change c f + word (reference D R v) ((embed D).path (K.left f)) 0 -
    word (reference D R v) ((embed D).path (K.right f)) 0 = _
  rw [word_reference, word_reference]

/-- The label comparison for the affine environment detects vanishing in
the respective projection kernels of Proposition 11.10. -/
theorem old_zero (f : K.F) :
    (environment D L R c v align).delta (Sum.inl f) = 0 ↔
      (frame L R K c align).delta f = 0 := by
  rw [← (label (source D L) (reference D R v)
    ((shape D).tgt (Sum.inl f))).injective.eq_iff, map_zero, old_defect,
    ← (label L R (K.tgt f)).injective.eq_iff, map_zero]

/-- Proposition 11.10. The image of any closed region tests exactly its
original reference laws. In particular this applies to the fixed part of the layout. -/
theorem part_fixed_iff (U : Closed K) :
    (part D U).Fixed (environment D L R c v align) ↔ U.Fixed (frame L R K c align) := by
  constructor
  · intro h f hf
    apply ((frame L R K c align).delta_zero_iff f).mp
    apply (old_zero D L R c v align f).mp
    exact ((environment D L R c v align).delta_zero_iff (Sum.inl f)).mpr
      (h (Sum.inl f) ⟨f, hf, rfl⟩)
  · rintro h _ ⟨f, hf, rfl⟩
    apply ((environment D L R c v align).delta_zero_iff (Sum.inl f)).mp
    apply (old_zero D L R c v align f).mpr
    exact ((frame L R K c align).delta_zero_iff f).mpr (h f hf)

end SHIGURE.Ariadne.Pin
