import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEntryMap

/-! # The affine chart leg acts over the original coefficient ring

## Implementation notes

The structural algebra maps use the two actual maps to Spec k.
The commutative square of the chart refinement identifies the
two composites, even when neither chart map is flat.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    {T U : Over (Spec (.of k))} (f : U ⟶ T)
    (p : Spec (.of R) ⟶ T.left) (q : Spec (.of S) ⟶ U.left)
    (g : Spec (.of S) ⟶ Spec (.of R)) (h : g ≫ p = q ≫ f.left)

include h in
/-- Theorem 8.6 uses the same scalar action on each chart of the
refinement as on the fixed coefficients in the additional equations. -/
theorem chartEntryMap_scalar (x : k) :
    chartEntryMap g (extraTestScalarMap (T := T) p x) =
      extraTestScalarMap (T := U) q x := by
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let u := (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv
  let y := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm x
  have comm : g ≫ p ≫ T.hom = q ≫ U.hom := by
    rw [← Category.assoc, h, Category.assoc, show f.left ≫ T.hom = U.hom from f.w]
  change u (g.appTop.hom (e.symm (e ((p ≫ T.hom).appTop.hom y)))) = u ((q ≫ U.hom).appTop.hom y)
  rw [e.symm_apply_apply, ← comm]
  rfl

/-- The chart map of Theorem 8.6 as a homomorphism over the actual
two induced algebra structures. -/
def chartEntryAlgHom (w : g ≫ p = q ≫ f.left) :
    letI : Algebra k R := (extraTestScalarMap (T := T) p).toAlgebra
    letI : Algebra k S := (extraTestScalarMap (T := U) q).toAlgebra
    R →ₐ[k] S := by
  letI : Algebra k R := (extraTestScalarMap (T := T) p).toAlgebra
  letI : Algebra k S := (extraTestScalarMap (T := U) q).toAlgebra
  exact ⟨chartEntryMap g, chartEntryMap_scalar f p q g w⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
