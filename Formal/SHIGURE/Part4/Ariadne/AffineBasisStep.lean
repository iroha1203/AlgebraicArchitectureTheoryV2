import Formal.SHIGURE.Part4.Ariadne.AffineBasisPath
import Formal.SHIGURE.Part4.Ariadne.AffineLawCoherence

/-! # Transporting signed comparisons with tables in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {a b : Quiver.Path x y}

/-- Move the specified comparison, as opposed to the defect,
through the suffix. Reverse steps negate this translation. -/
def offset : Step K.toFaces a b → A
  | .positive f _ p => carry T p (c f)
  | .negative f _ p => -carry T p (c f)

/-- The two lookups compute the whole transported comparison
because the actual suffix is an invertible affine map. -/
theorem suffix_table (f : K.F) (p : Quiver.Path (K.tgt f) y) :
    arrow ((frame L R K c align).suffix f p) = shift k (carry (table ∘ R) p (c f)) := by
  have h := (frame L R K c align).suffix_spec f p
  rw [reference_path, compare] at h
  rw [carry_table]
  apply mul_right_cancel (b := word R p)
  exact h.trans (move (word R p) (c f))

/-- The inverse of an upper translation acts by the negative vector. -/
theorem reverse_shift (v : A) :
    arrow ((upper (shift k v))⁻¹) = shift k (-v) := by
  apply mul_right_cancel (b := shift k v)
  change arrow ((upper (shift k v))⁻¹ * upper (shift k v)) = _
  rw [inv_mul_cancel]
  apply AffineEquiv.ext
  intro x
  change x = -v + (v + x)
  rw [neg_add_cancel_left]

/-- Theorem 11.13. The operation calculated from a signed step
is the actual vertical automorphism in Construction 11.2. -/
theorem offset_table (e : Step K.toFaces a b) :
    arrow ((frame L R K c align).move e) = shift k (offset (table ∘ R) K c e) := by
  cases e with
  | positive f _ p => exact suffix_table L R K c align f p
  | negative f _ p =>
    have h : (frame L R K c align).suffix f p =
        upper (shift k (carry (table ∘ R) p (c f))) :=
      arrow_injective (suffix_table L R K c align f p)
    change arrow (((frame L R K c align).suffix f p)⁻¹) = _
    rw [h, reverse_shift, offset]

end SHIGURE.Ariadne.AffineTower
