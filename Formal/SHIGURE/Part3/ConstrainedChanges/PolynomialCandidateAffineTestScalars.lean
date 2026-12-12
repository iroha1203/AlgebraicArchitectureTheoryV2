import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraEvaluation

/-! # The coefficient map of the original affine scheme test -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory

variable {k : Type u} [CommRing k] {T : Over (Spec (.of k))}

/-- The scalar map of an affine test comes from its actual composite to the
original Spec k. -/
noncomputable def extraTestScalarMap {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ T.left) :
    k →+* R :=
  (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom.comp
    (((q ≫ T.hom).appTop.hom).comp (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.toRingHom)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
