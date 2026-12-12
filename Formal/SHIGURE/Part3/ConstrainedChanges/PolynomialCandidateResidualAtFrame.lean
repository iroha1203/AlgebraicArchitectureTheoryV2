import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateResidualGL

/-! # Comparisons in a specified translated frame

## Implementation notes

Identify the frame once, before specializing to a common
refinement of two covers. The equivalence preserves every entry.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open RealizationFamilies.Quotient PolynomialCandidateComparisonFrames SemanticChanges MvPolynomial

variable {X : Scheme.{u}} {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds U.signature)
    (A : SheafPolynomialModel X S m d.toSheaf) (B : SheafPolynomialModel X U n e.toSheaf)
    (i : Interpretation S U) (R : FppfCover.{u,u} X)
    (a : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (m s) ≅
      ((A.pullback (R.f r)).str.carrier s))
    (b : ∀ (r : R.I₀) t, Marked.freeModuleSheaf (R.X r) (n t) ≅
      ((B.pullback (R.f r)).str.carrier t))
    (h : ∀ s, n (i.onSort s) = m s) (r : R.I₀)

local notation "target" => fun j s => rankFrame (h s) (b j (i.onSort s))

/-- Theorem 8.6. Transport the comparison equivalence to a
specified translated frame without changing the matrix array. -/
def residualAtFrame [IsAffine (R.X r)]
    (t : ∀ (j : R.I₀) s, Marked.freeModuleSheaf (R.X j) (m s) ≅
      ((B.pullback (R.f j)).str.carrier (i.onSort s)))
    (eq : t = target) :
    {E : ResidualGL d e A B i R a b h r ≃ ChartGL A B i R a t r //
      ∀ G, (E G).matrices = G.val} := by
  subst t
  exact ⟨residualGLEquiv d e A B i R a b h r, fun _ => rfl⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
