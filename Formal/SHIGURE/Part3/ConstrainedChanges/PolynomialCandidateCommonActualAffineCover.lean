import Mathlib.AlgebraicGeometry.Cover.Open

/-! # Affine refinement over a test in Theorem 8.6

## Implementation notes

Refine the pullback of the cover using the affine refinement of its
open cover. The preimages of affine charts along an arbitrary test map
need not themselves be affine. Retain both legs and the square over the
base to compare frames in the original diagram.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{u}} (A : Scheme.AffineOpenCover.{u,u} X)

/-- On an arbitrary actual test, the pulled chart cover admits a common
affine refinement of all induced test pieces. -/
noncomputable def actualAffineTestCover (q : Y ⟶ X) : Scheme.AffineOpenCover.{u,u} Y :=
  Scheme.OpenCover.affineRefinement (A.openCover.pullback₁ q)

/-- Each affine test piece is assigned its original chart index. -/
noncomputable def actualAffineTestCover_chartIndex (q : Y ⟶ X) (r : (actualAffineTestCover A q).I₀) :
    A.I₀ :=
  (Scheme.OpenCover.fromAffineRefinement (A.openCover.pullback₁ q)).s₀ r

/-- Every chosen affine test piece maps to its original chart. -/
noncomputable def actualAffineTestCover_chartMap (q : Y ⟶ X) (r : (actualAffineTestCover A q).I₀) :
    Spec ((actualAffineTestCover A q).X r) ⟶ Spec (A.X (actualAffineTestCover_chartIndex A q r)) :=
  (Scheme.OpenCover.fromAffineRefinement (A.openCover.pullback₁ q)).h₀ r ≫
    Scheme.Cover.pullbackHom A.openCover q (actualAffineTestCover_chartIndex A q r)

/-- The chart map retains the actual base map of the test. -/
theorem actualAffineTestCover_chartMap_comp (q : Y ⟶ X) (r : (actualAffineTestCover A q).I₀) :
    actualAffineTestCover_chartMap A q r ≫ A.f (actualAffineTestCover_chartIndex A q r) =
      (actualAffineTestCover A q).f r ≫ q := by
  let D := A.openCover.pullback₁ q
  let h := Scheme.OpenCover.fromAffineRefinement D
  let i := h.s₀ r
  change (h.h₀ r ≫ Scheme.Cover.pullbackHom A.openCover q i) ≫ A.openCover.f i = _
  rw [Category.assoc, Scheme.Cover.pullbackHom_map, ← Category.assoc, h.w₀]
  exact rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
