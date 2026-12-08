import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitWitness
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateScalarFppf

/-! # Effective recovery of the original scalar inverse from actual chart witnesses -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory MvPolynomial IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : T.left.AffineOpenCover} (A : ExplicitAffineAtlas P U)

/-- An original prescribed unit scalar with actual inverse entries on the
atlas has one global inverse. Its exact restrictions recover those same
entries on the original supplied charts. -/
theorem chartExtraWitness_inverse_descends (i : P.UnitName) (value : Γ(T.left, ⊤))
    (witness : ∀ r, A.ChartExtraWitness (T := T) r)
    (reads : ∀ r, A.chartUnitValue (T := T) r i =
      (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom value)) :
    ∃! inverse : Γ(T.left, ⊤), inverse * value = 1 ∧ ∀ r,
      (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom inverse) = A.chartInverse (T := T) (witness r) i := by
  have localUnit (r : U.I₀) : IsUnit ((U.f r).appTop.hom value) := by
    letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
    let e := (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv
    have original : IsUnit (A.chartUnitValue (T := T) r i) :=
      isUnit_iff_exists_inv'.mpr ⟨A.chartInverse (T := T) (witness r) i, (witness r).inverse_mul i⟩
    have restricted : IsUnit (e ((U.f r).appTop.hom value)) := (reads r) ▸ original
    have pulled := restricted.map e.symm.toMonoidHom
    change IsUnit (e.symm (e ((U.f r).appTop.hom value))) at pulled
    rwa [RingEquiv.symm_apply_apply] at pulled
  have unit := PolynomialEvaluationChart.section_unit_of_fppf T (affineAtlasCover U) value localUnit
  let inverse : Γ(T.left, ⊤) := ↑(unit.unit⁻¹)
  have product : inverse * value = 1 := unit.val_inv_mul
  refine ⟨inverse, ⟨product, ?_⟩, fun other agrees => unit.mul_right_cancel (agrees.1.trans product.symm)⟩
  intro r
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  let e := (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv
  let f := e.toRingHom.comp (U.f r).appTop.hom
  have mapped : f inverse * f value = 1 := by rw [← map_mul, product, map_one]
  have stored : A.chartInverse (T := T) (witness r) i * f value = 1 :=
    (congrArg (fun scalar => A.chartInverse (T := T) (witness r) i * scalar) (reads r)).symm.trans ((witness r).inverse_mul i)
  exact (unit.map f.toMonoidHom).mul_right_cancel (mapped.trans stored.symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
