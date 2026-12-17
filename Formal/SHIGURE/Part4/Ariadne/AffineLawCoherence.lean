import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame
import Formal.SHIGURE.Part4.Ariadne.PastingClosure

/-! # Evaluating the two affine comparisons on a three-cell in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

/-- The two affine operations agree on every vector precisely when
the pasted vertical automorphisms satisfy the coherence of Setting 11.1. -/
theorem paste_apply_iff_coherent :
    (∀ (g : K.G) (x : A),
      (show A ≃ᵃ[k] A from arrow ((frame L R K c align).paste (K.upper g))) x =
      (show A ≃ᵃ[k] A from arrow ((frame L R K c align).paste (K.lower g))) x) ↔
      (frame L R K c align).Coherent := by
  constructor
  · intro h g
    apply arrow_injective
    apply AffineEquiv.ext (k := k)
    exact h g
  · intro h g x
    rw [h g]

/-- Theorem 11.13. Evaluating the actual affine comparisons on each
three-cell tests exactly the cocycle equation for the defect of (11.11). -/
theorem paste_apply_iff_closed :
    (∀ (g : K.G) (x : A),
      (show A ≃ᵃ[k] A from arrow ((frame L R K c align).paste (K.upper g))) x =
      (show A ≃ᵃ[k] A from arrow ((frame L R K c align).paste (K.lower g))) x) ↔
      (selection L R).d2 K (frame L R K c align).delta = 0 :=
  (paste_apply_iff_coherent L R K c align).trans (frame L R K c align).coherent_iff

end SHIGURE.Ariadne.AffineTower
