import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraWitnessCocycle
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAtlasCriterion

/-! # Descent of the inverse records on every allowed affine test

## Implementation notes

Use the independent atlas criterion to reflect the equations
and units. Changing frame always recomputes the inverse from the
new value. It need not preserve the scalar from another frame.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
    {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) (decl : OriginalExtraCoordinates P T)
    (inv : A.OriginalAllowedExtrasInvariant decl) (admitted : A.admitsMarkedAtlas decl)
    {q : Spec (.of R) ⟶ T.left} {a b c : A.OriginalAffineTest q}
    (ha : OriginalAffineTest.Allowed A a decl) (hb : OriginalAffineTest.Allowed A b decl)
    (hc : OriginalAffineTest.Allowed A c decl)

/-- Theorem 8.6. The atlas of Definition 8.5 suffices to reconstruct
the original equations and every inverse on any allowed affine test. -/
def atlasInverseRecord (h : OriginalAffineTest.Allowed A a decl) :
    OriginalAffineTest.ExtraWitness A a := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact (((A.admitsMarkedAtlas_iff decl inv).mp admitted).2 R q a h).toWitness

local notation "record" => atlasInverseRecord A decl inv admitted

/-- Theorem 8.6. A comparison takes the actual inverse record to
the unique one on the new frame, irrespective of the first value. -/
theorem atlasInverseRecord_change :
    A.transferAllowedExtraWitness decl inv ha hb (record ha) = record hb := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique _ _

/-- Theorem 8.6. On each common test, transporting through any
intermediate allowed frame or directly gives the record reconstructed
from descent on the final frame of Definition 8.5. -/
theorem atlasInverseRecord_triple :
    A.transferAllowedExtraWitness decl inv hb hc
        (A.transferAllowedExtraWitness decl inv ha hb (record ha)) = record hc ∧
      A.transferAllowedExtraWitness decl inv ha hc (record ha) = record hc := by
  have direct := A.atlasInverseRecord_change decl inv admitted ha hc
  exact ⟨(A.allowedExtraWitness_cocycle decl inv ha hb hc (record ha)).trans direct, direct⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
