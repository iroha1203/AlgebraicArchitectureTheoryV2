import Formal.SHIGURE.Part4.Ariadne.AffineLawDefect
import Formal.SHIGURE.Part4.Ariadne.ScopeFixed

/-! # Testing the fixed subpresentation in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

/-- The fixed hypothesis is checked on precisely the retained
faces by evaluation at the origin. The linear parts agree by
the face hypothesis of Theorem 11.13. -/
theorem fixed_iff (P : Closed K) :
    P.Fixed (frame L R K c align) ↔
      ∀ f ∈ P.faces, c f + word R (K.left f) 0 = word R (K.right f) 0 := by
  unfold Closed.Fixed
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  rw [← (frame L R K c align).delta_zero_iff,
    ← (label L R (K.tgt f)).injective.eq_iff, map_zero, delta, sub_eq_zero]

end SHIGURE.Ariadne.AffineTower
