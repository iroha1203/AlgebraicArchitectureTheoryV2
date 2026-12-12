import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseComposite

/-! # Pulling the complete inverse family to the new diagram

## Implementation notes

Evaluate the old record on the composite frame. This construction
requires neither a chosen cover nor a proof of invariance. Use
uniqueness to identify it with reconstruction after descent.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (decl : OriginalExtraCoordinates P T)

/-- Theorem 8.6. Pull back all records using the original
equations on the composite tests of Definition 8.5. -/
def pullInverseFamily (w : A.InverseFamily decl) :
    (A.pullback f).InverseFamily (decl.pullback f) := by
  intro R inst q a ha
  let c := A.compositeTest f q a
  have h : A.HasOriginalExtrasOn decl c := by
    letI : Algebra k R := (extraTestScalarMap (T := T) (q ≫ f.left)).toAlgebra
    have allowed := A.compositeTest_allowed f decl q a ha
    exact ⟨allowed, (w R _ c allowed).conditions⟩
  letI : Algebra k R := (extraTestScalarMap (T := U) q).toAlgebra
  exact (((A.compositeTest_valid_iff f q a decl).mpr h).2).toWitness

/-- In Theorem 8.6 recovery commutes with every coefficient change
on the whole family. The assumptions live only on the source. -/
theorem recoveredInverses_pullback (stable : A.OriginalAllowedExtrasInvariant decl)
    (h : A.admitsMarkedAtlas decl) :
    A.pullInverseFamily f decl (A.recoveredInverses decl stable h) =
      (A.pullback f).recoveredInverses (decl.pullback f)
        (A.allowedExtrasInvariant_pullback f decl stable)
        (A.admitsMarkedAtlas_pullback f decl h) :=
  (A.pullback f).inverseFamily_unique _ _ _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
