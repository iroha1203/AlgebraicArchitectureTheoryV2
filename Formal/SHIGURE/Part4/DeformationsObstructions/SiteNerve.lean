import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! # The nonempty ordered fiber products in Section 12.7

## Implementation notes

A product in Over W remembers both the structural map to W and the
projection for each position. A set of indices would identify different
projections from a self-intersection. Requiring all finite limits of C
would impose extra existence assumptions beyond the given cover.
-/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}

/-- A choice of finite fiber products of cover members over W.
Every tuple is allowed, including tuples with repetitions. -/
structure Nerve where
  /-- The object over W at a tuple. -/
  obj : ∀ {n : ℕ}, (Fin (n + 1) → I) → Over W
  /-- One projection for each occurrence of a cover member. -/
  proj : ∀ {n : ℕ} (s : Fin (n + 1) → I) (i : Fin (n + 1)), obj s ⟶ U (s i)
  /-- The projections exhibit the product in the slice. -/
  limit : ∀ {n : ℕ} (s : Fin (n + 1) → I),
    IsLimit (Fan.mk (obj s) (proj s))

/-- The products postulated in Section 12.7 suffice, without any
assumption about products of other objects of the site. -/
def nerve (h : ∀ (n : ℕ) (s : Fin (n + 1) → I), HasProduct (U ∘ s)) : Nerve U where
  obj s := by
    letI := h _ s
    exact ∏ᶜ (U ∘ s)
  proj s i := by
    letI := h _ s
    exact Pi.π (U ∘ s) i
  limit s := by
    letI := h _ s
    exact productIsProduct (U ∘ s)

end SHIGURE.SiteCech
