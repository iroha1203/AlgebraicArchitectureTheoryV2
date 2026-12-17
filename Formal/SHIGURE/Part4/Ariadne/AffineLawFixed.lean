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
  rw [P.fixed_iff, funext_iff]
  have test (f : P.faces) :
      P.delta (frame L R K c align) f = 0 ↔
        c f.val + word R (K.left f.val) 0 = word R (K.right f.val) 0 := by
    rw [Closed.delta_apply, ← (label L R (K.tgt f.val)).injective.eq_iff,
      map_zero, delta, sub_eq_zero]
  exact ⟨fun h f hf => (test ⟨f, hf⟩).mp (h ⟨f, hf⟩),
    fun h f => (test f).mpr (h f.val f.property)⟩

end SHIGURE.Ariadne.AffineTower
