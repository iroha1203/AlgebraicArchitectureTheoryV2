import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitWitness

/-! # The literal unit inverse cocycle on actual chart refinements -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory MvPolynomial IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : T.left.AffineOpenCover} (A : ExplicitAffineAtlas P U)
    {Y : Scheme.{u}} {q : Y ⟶ T.left}

/-- Two actual chart witnesses restrict to the same inverse when their
original evaluations are the restrictions of the same prescribed scalar. -/
theorem chartExtraWitness_inverse_agrees (i : P.UnitName) (value : Γ(T.left, ⊤))
    {r s : U.I₀} (p : Y ⟶ Spec (U.X r)) (p' : Y ⟶ Spec (U.X s))
    (over : p ≫ U.f r = q) (over' : p' ≫ U.f s = q)
    (source : A.ChartExtraWitness (T := T) r) (target : A.ChartExtraWitness (T := T) s)
    (left : A.chartUnitValue (T := T) r i =
      (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom value))
    (right : A.chartUnitValue (T := T) s i =
      (Scheme.ΓSpecIso (U.X s)).commRingCatIsoToRingEquiv ((U.f s).appTop.hom value)) :
    chartScalarPullback (U := U) (r := r) p (A.chartInverse (T := T) source i) =
      chartScalarPullback (U := U) (r := s) p' (A.chartInverse (T := T) target i) := by
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  letI : Algebra k (U.X s) := (extraTestScalarMap (T := T) (U.f s)).toAlgebra
  let f := chartScalarPullback (U := U) (r := r) p
  let g := chartScalarPullback (U := U) (r := s) p'
  have l : f (A.chartUnitValue (T := T) r i) = q.appTop.hom value :=
    (congrArg f left).trans (chartScalarPullback_base (U := U) (r := r) p over value)
  have r' : g (A.chartUnitValue (T := T) s i) = q.appTop.hom value :=
    (congrArg g right).trans (chartScalarPullback_base (U := U) (r := s) p' over' value)
  exact source.mapped_inverse_eq_of_same_unit target i f g (l.trans r'.symm)

/-- On a literal common refinement of three original chart maps, the
stored inverse coordinates agree along successive comparisons and directly. -/
theorem chartExtraWitness_inverse_cocycle (i : P.UnitName) (value : Γ(T.left, ⊤))
    (witness : ∀ r, A.ChartExtraWitness (T := T) r)
    (reads : ∀ r, A.chartUnitValue (T := T) r i =
      (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom value))
    {r s t : U.I₀} (first : Y ⟶ Spec (U.X r)) (middle : Y ⟶ Spec (U.X s))
    (last : Y ⟶ Spec (U.X t)) (firstOver : first ≫ U.f r = q)
    (middleOver : middle ≫ U.f s = q) (lastOver : last ≫ U.f t = q) :
    let a := chartScalarPullback (U := U) (r := r) first (A.chartInverse (T := T) (witness r) i)
    let b := chartScalarPullback (U := U) (r := s) middle (A.chartInverse (T := T) (witness s) i)
    let c := chartScalarPullback (U := U) (r := t) last (A.chartInverse (T := T) (witness t) i)
    a = b ∧ b = c ∧ a = c := by
  have firstStep := A.chartExtraWitness_inverse_agrees (T := T) i value first middle firstOver middleOver
    (witness r) (witness s) (reads r) (reads s)
  have secondStep := A.chartExtraWitness_inverse_agrees (T := T) i value middle last middleOver lastOver
    (witness s) (witness t) (reads s) (reads t)
  exact ⟨firstStep, secondStep, firstStep.trans secondStep⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
