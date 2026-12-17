import Formal.SHIGURE.Part4.Ariadne.AffineLawPath
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect

/-! # Translation comparisons in the affine model of Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

/-- Theorem 11.13. Equal linear parts on the two words are the
only face hypothesis needed to form this frame. -/
def frame (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear) :
    Frame K (selection L R) where
  bijective := bijective L R
  compare f := upper (shift k (c f))
  aligns f := by
    rw [reference_path, reference_path, Functor.map_comp, arrow_upper, linear_map,
      linear_map, linear_map, shift_linear, align f]
    exact one_mul ((word R (K.right f)).linear)
  central f a := (centralizes_kernel_iff (upper (shift k (c f)))).mpr
    ⟨c f, rfl⟩ ((selection L R).vertical a)

/-- The comparison on a face acts by the specified translation. -/
theorem compare (f : K.F) :
    arrow ((frame L R K c align).compare f) = shift k (c f) := rfl

end SHIGURE.Ariadne.AffineTower
