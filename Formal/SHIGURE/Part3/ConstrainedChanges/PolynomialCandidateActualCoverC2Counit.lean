import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent

/-! # Canonical C2 counits on independently given actual models -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations

variable {σ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial] {I : Type u}
    (L : I → ActualPolynomialEquation σ) (rank : σ.SortType → ℕ) (d : SheafPolynomialDegreeBounds σ)
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : SheafPolynomialModel X (equationTheory L) rank d)

/-- Comparison data pulled from an independently specified actual vertex. -/
abbrev actualVertexDatum :=
  (fppfPolynomialComparison (equationTheory L) rank d cover).obj M

/-- The actual effective model obtained from the canonical atlas. -/
abbrev actualC2Model :=
  polynomialDescendedModel L rank d cover (actualVertexDatum L rank d cover M)

/-- Lift the actual comparison counit back to the independently specified
model by the original fppf fully faithful functor. -/
noncomputable def actualC2Counit :
    actualC2Model L rank d cover M ≅ M :=
  (fppfPolynomialComparison_fullyFaithful (equationTheory L) rank d cover).preimageIso
    (polynomialDescendedComparisonIso L rank d cover (actualVertexDatum L rank d cover M))

/-- The actual global comparison restricts exactly to the entire original
local C2 counit. This holds before inserting any constrained chart model. -/
theorem actualC2Counit_pullback (r : cover.I₀) :
    (sheafPolynomialModelPullback (cover.f r)).mapIso (actualC2Counit L rank d cover M) =
      polynomialDescendedLocalModelIso L rank d cover (actualVertexDatum L rank d cover M) r := by
  apply Iso.ext
  let D := actualVertexDatum L rank d cover M
  let c := polynomialDescendedComparisonIso L rank d cover D
  change (actualC2Counit L rank d cover M).hom.pullback (cover.f r) =
    (polynomialDescendedLocalModelIso L rank d cover D r).hom
  exact polynomialComparisonPreimage_recovers (equationTheory L) rank d cover c.hom r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
