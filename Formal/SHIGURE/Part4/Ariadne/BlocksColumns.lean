import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Image bases from actual columns in Theorem 11.7

## Implementation notes

A generic complement would give a section but need not select
columns of the given matrix. Work in the range and select an
independent spanning subfamily of the images of the source basis.
-/

noncomputable section
namespace SHIGURE.Ariadne.Blocks
open Module
universe u v w t
variable {k : Type u} [Field k] {X : Type v} {V : Type w}
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
  {I : Type t} (D : X →ₗ[k] V) (b : Basis I k X)

/-- The columns span the whole range, including when the range is zero. -/
theorem span_range :
    Submodule.span k (Set.range (D.rangeRestrict ∘ b)) = ⊤ := by
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  exact D.range_rangeRestrict

/-- Select distinct column indices giving a basis of the image. -/
theorem columns :
    ∃ (J : Type t) (f : J → I) (c : Basis J k (LinearMap.range D)),
      Function.Injective f ∧ ∀ j, c j = D.rangeRestrict (b (f j)) := by
  obtain ⟨J, f, hf, hs, hi⟩ := exists_linearIndependent' k (D.rangeRestrict ∘ b)
  rw [span_range] at hs
  refine ⟨J, f, Basis.mk hi hs.ge, hf, fun j => ?_⟩
  exact Basis.mk_apply _ _ _

end SHIGURE.Ariadne.Blocks
