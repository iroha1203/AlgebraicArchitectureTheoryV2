import Formal.SHIGURE.Part4.Ariadne.EliminateSection

/-! # Evaluating another chosen section in Theorem 11.7

## Implementation notes

A supplied section acts only on the image. Compose it with the image
projection already computed during elimination. This supplies a total
linear map to the encoding algorithm even on invalid inputs.
-/

namespace SHIGURE.Ariadne.Replan
open Blocks
universe o u v
variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y) (s : Blocks.Section D) (T : Y →ₗ[k] X)

/-- Step 5. The image projection followed by the new section, using
the same generalized inverse as the original generation. -/
def extend : Y →ₗ[k] X := s.lift.comp (D.rangeRestrict.comp T)

/-- Step 5. The projection acts identically on every valid residual,
so the algorithm works for an arbitrary change of section. -/
theorem extend_apply (h : ∀ x, D (T (D x)) = D x) (y : LinearMap.range D) :
    extend D s T y.val = s.lift y := by
  apply congrArg s.lift
  apply Subtype.ext
  obtain ⟨x, hx⟩ := y.property
  change D (T y.val) = y.val
  rw [← hx, h]

/-- Theorem 11.7, step 5. The basis hypotheses of finite elimination
supply the projection identity, with no extra condition on the new lift. -/
theorem computed [DecidableEq k] (cols : List X) (rows : List (Y →ₗ[k] k))
    (span : Submodule.span k {x | x ∈ cols} = ⊤)
    (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y') (y : LinearMap.range D) :
    extend D s (Eliminate.solve D cols rows) y.val = s.lift y :=
  extend_apply D s _ (Eliminate.generalized D cols rows span sep) y

end SHIGURE.Ariadne.Replan
