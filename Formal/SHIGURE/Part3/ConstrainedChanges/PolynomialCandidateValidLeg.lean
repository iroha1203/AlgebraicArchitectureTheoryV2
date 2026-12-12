import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasAllowedLeg

/-! # A valid presentation on an arbitrary affine overlap

## Implementation notes

Carry the two parts of the test criterion together. The map
to the base is fixed before comparing charts.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
    {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) (decl : OriginalExtraCoordinates P T)
    {q : Spec (.of R) ⟶ T.left} {a : A.OriginalAffineTest q}

variable {S' : Type u} [CommRing S'] (p : Spec (.of S') ⟶ T.left)
    (g : Spec (.of S') ⟶ Spec (.of R)) (h : g ≫ q = p)
    (valid : A.HasOriginalExtrasOn decl a)

/-- Theorem 8.6. The leg into a valid chart of Definition 8.5
induces an allowed frame on the specified common test. -/
def validLeg (t : A.HasOriginalExtrasOn decl a) :
    {d : A.OriginalAffineTest p // A.HasOriginalExtrasOn decl d} :=
  ⟨(A.allowedTestOver decl h (A.pulledOriginalTest_allowed decl a g t.1)).val,
    by
      subst p
      exact ⟨A.pulledOriginalTest_allowed decl a g t.1, A.pulledOriginalTest_extra a g t.2⟩⟩

/-- Theorem 8.6. The induced valid frame retains exactly the
inverse variable computed on the original affine leg. -/
theorem validLeg_inverse (j : P.UnitName) (x : S')
    (e : letI : Algebra k S' := (extraTestScalarMap (T := T) (g ≫ q)).toAlgebra
         ∀ w : OriginalAffineTest.ExtraWitness A (A.pulledOriginalTest a g), w.inverse j = x) :
    letI : Algebra k S' := (extraTestScalarMap (T := T) p).toAlgebra
    ∀ w : OriginalAffineTest.ExtraWitness A (A.validLeg decl p g h valid).val, w.inverse j = x :=
  A.allowedTestOver_inverse decl (A.pulledOriginalTest_allowed decl a g valid.1) h j x e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
