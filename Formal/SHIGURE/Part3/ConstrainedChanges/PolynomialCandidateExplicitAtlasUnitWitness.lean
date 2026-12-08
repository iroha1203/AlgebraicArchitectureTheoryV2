import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAffineAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalUnitInverseAgreement

/-! # The actual sections and inverses of an independently supplied atlas -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory MvPolynomial IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : T.left.AffineOpenCover} (A : ExplicitAffineAtlas P U)

/-- An atlas inverse record is the actual unit witness of its stored chart arrays. -/
abbrev ChartExtraWitness (r : U.I₀) :=
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  ((A.core r).data).OriginalExtraWitness

/-- Read the stored inverse in the coefficient algebra of the actual chart. -/
def chartInverse {r : U.I₀} (witness : A.ChartExtraWitness (T := T) r) (i : P.UnitName) : U.X r :=
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  witness.inverse i

/-- Evaluate the original unit polynomial on the actual independently stored chart. -/
def chartUnitValue (r : U.I₀) (i : P.UnitName) : U.X r :=
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  aeval ((A.core r).data).coordinates (P.unitValue i)

variable {Y : Scheme.{u}} {r : U.I₀}

/-- The actual scalar pullback from the given affine chart to a comparison test. -/
def chartScalarPullback (p : Y ⟶ Spec (U.X r)) : U.X r →+* Γ(Y, ⊤) :=
  p.appTop.hom.comp (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv.symm.toRingHom

/-- A scalar prescribed on the original base pulls back along the actual
chart leg by the same map as its actual map to the base. -/
theorem chartScalarPullback_base (p : Y ⟶ Spec (U.X r)) {q : Y ⟶ T.left}
    (over : p ≫ U.f r = q) (a : Γ(T.left, ⊤)) :
    chartScalarPullback (U := U) (r := r) p ((Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom a)) =
      q.appTop.hom a := by
  change p.appTop.hom ((Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv.symm
    ((Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom a))) = _
  rw [RingEquiv.symm_apply_apply]
  have triangle : (U.f r).appTop ≫ p.appTop = q.appTop :=
    (Scheme.Hom.comp_appTop p (U.f r)).symm.trans (congrArg (fun leg : Y ⟶ T.left => leg.appTop) over)
  exact congrArg (fun map : Γ(T.left, ⊤) ⟶ Γ(Y, ⊤) => map.hom a) triangle

/-- The literal inverse coordinate restricts with its defining unit equation
along any actual chart leg. -/
theorem chartExtraWitness_restrict_inverse_mul (p : Y ⟶ Spec (U.X r))
    (w : A.ChartExtraWitness (T := T) r) (i : P.UnitName) :
    chartScalarPullback (U := U) (r := r) p (A.chartInverse (T := T) w i) * chartScalarPullback (U := U) (r := r) p (A.chartUnitValue (T := T) r i) = 1 := by
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  rw [← map_mul]
  exact (congrArg (chartScalarPullback (U := U) (r := r) p) (w.inverse_mul i)).trans (map_one _)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
