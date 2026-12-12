import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTranslatedResiduals

/-! # Coefficient solutions on a common comparison chart

## Implementation notes

Use the target model in all its original sorts, before
transporting the output rows of the GLs along the rank equality.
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

/-- Definition 8.5. A GL family subject only to coefficient
equations on this chart, before the double-overlap equations. -/
abbrev ResidualGL [IsAffine (R.X r)] :=
  {G : PolynomialBasisFamily Γ(R.X r, ⊤) m //
    let L := (A.pullback (R.f r)).toChartNaturalModel d (a r)
    let K := (B.pullback (R.f r)).toChartNaturalModel e (b r)
    let M := translatedMatrices i.onSort h G
    (∀ f j ν, coeff ν (totalLinearResidual i L K M f j) = 0) ∧
    (∀ q j ν, coeff ν (quantityLinearResidual i L K M q j) = 0)}

/-- Theorem 8.6. Restrict the identity on all the given entries
by the two directions of the primitive coefficient criterion. -/
def residualGLEquiv [IsAffine (R.X r)] :
    ResidualGL d e A B i R a b h r ≃ ChartGL A B i R a target r where
  toFun G := ⟨G.val, (translated_preserves_iff d e _ _ (a r) (b r) i h G.val).mpr G.property⟩
  invFun G := ⟨G.matrices, (translated_preserves_iff d e _ _ (a r) (b r) i h G.matrices).mp
    G.preserves⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
