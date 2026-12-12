import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitCocycle
import Formal.SHIGURE.Part2.Schemes.FppfPairwiseModuleDescent

/-! # Compatible unit inverses on the literal triple overlap of an original atlas -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : T.left.AffineOpenCover} (A : ExplicitAffineAtlas P U)

/-- The three literal original chart overlaps identify the stored inverse
by the two successive legs and by the original direct comparison. -/
theorem chartExtraWitness_inverse_on_triple (i : P.UnitName) (value : Γ(T.left, ⊤))
    (witness : ∀ r, A.ChartExtraWitness (T := T) r)
    (reads : ∀ r, A.chartUnitValue (T := T) r i =
      (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom value))
    (r s t : U.I₀) :
    let a := chartScalarPullback (U := U) (r := r) (pairwiseTripleFirst U.f r s t) (A.chartInverse (T := T) (witness r) i)
    let b := chartScalarPullback (U := U) (r := s) (pairwiseTripleMiddle U.f r s t) (A.chartInverse (T := T) (witness s) i)
    let c := chartScalarPullback (U := U) (r := t) (pairwiseTripleLast U.f r s t) (A.chartInverse (T := T) (witness t) i)
    a = b ∧ b = c ∧ a = c := by
  have middle : pairwiseTripleMiddle U.f r s t ≫ U.f s = pairwiseTripleFirst U.f r s t ≫ U.f r := by
    simp only [pairwiseTripleMiddle, pairwiseTripleFirst, Category.assoc]
    rw [pullback.condition (f := U.f r) (g := U.f s)]
  exact A.chartExtraWitness_inverse_cocycle (T := T) i value witness reads
    (pairwiseTripleFirst U.f r s t) (pairwiseTripleMiddle U.f r s t) (pairwiseTripleLast U.f r s t)
    rfl middle (pairwiseTriple_base_eq U.f r s t).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
