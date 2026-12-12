import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInversePullback

/-! # Reading the individual descended inverse

## Implementation notes

Fix the test algebra before projecting any coordinate. This
also works on charts of a re-evaluated candidate.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) (decl : OriginalExtraCoordinates P T)
    (inv : A.OriginalAllowedExtrasInvariant decl) (admitted : A.admitsMarkedAtlas decl)
    {q : Spec (.of R) ⟶ T.left} {a b c : A.OriginalAffineTest q}
    (ha : OriginalAffineTest.Allowed A a decl) (hb : OriginalAffineTest.Allowed A b decl)
    (hc : OriginalAffineTest.Allowed A c decl)
local notation "record" => atlasInverseRecord A decl inv admitted

/-- Theorem 8.6. Read the unique inverse scalar of Definition 8.5
on an allowed affine frame over the actual test algebra. -/
def atlasInverse (h : OriginalAffineTest.Allowed A a decl) (j : P.UnitName) : R :=
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  (record h).inverse j

/-- Theorem 8.6. Agreement of the extracted data fixes the inverse
variable of every proposed local record of Definition 8.5. -/
theorem atlasInverse_of_data (x : P.RawData R) (e : OriginalAffineTest.readout A a = x)
    (j : P.UnitName) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    ∀ w : x.OriginalExtraWitness, A.atlasInverse decl inv admitted ha j = w.inverse j := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  subst x
  intro w
  have eq := PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique (record ha) w
  exact congrArg (fun t => t.inverse j) eq

/-- Theorem 8.6. Read the transported inverse along the original leg. -/
theorem atlasInverse_pullback (g : Spec (.of S) ⟶ Spec (.of R)) (j : P.UnitName) :
    A.atlasInverse decl inv admitted (A.pulledOriginalTest_allowed decl a g ha) j =
      chartEntryMap g (A.atlasInverse decl inv admitted ha j) :=
  A.atlasInverseRecord_pullback decl inv admitted ha g j

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
