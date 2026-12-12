import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMatrixWords
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocallyMarkedAtlasEquiv

/-! # Generation of every fixed identification

## Implementation notes

Use a separate pair of matrices for each named block and
each of its sorts, including repeated ambient carriers.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : PolynomialDiagramSpec k)

/-- Definition 8.5. The words for a fixed identification and
its inverse, with both products checked in each sort. -/
abbrev FixedWords (R : Type u) [CommRing R] [Algebra k R] :=
  ∀ f : P.FixedBlock, ∀ s, InverseWords P R (P.fixedRank f s)

/-- Definition 8.5. Decode every signed or unsigned fixed block
before testing its compatibility with the primitive operations. -/
def fixedValues (w : FixedWords P R) (f : P.FixedBlock) : PolynomialBasisFamily R (P.fixedRank f) :=
  fun s => inverseWordsGL P (w f s)

open IndependentMarkedDiagram

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (D : ExplicitAffineAtlas P U) (r : U.I₀)

/-- Theorem 8.6. Generate the two actual arrays for every named
identification, one scalar expression per matrix entry. -/
def fixedQuote (B : D.chartFixedArrays T r) :
    letI := (IndependentMarkedDiagram.extraTestScalarMap (T := T) (U.f r)).toAlgebra
    FixedWords P (U.X r) :=
  letI := (IndependentMarkedDiagram.extraTestScalarMap (T := T) (U.f r)).toAlgebra
  fun f s => inverseWordsQuote P ((B f).matrices s)

/-- Theorem 8.6. These finite words yield all original GLs in
the local ring, including all the inverses. -/
theorem fixedQuote_values (B : D.chartFixedArrays T r) (f : P.FixedBlock) :
    letI := (IndependentMarkedDiagram.extraTestScalarMap (T := T) (U.f r)).toAlgebra
    fixedValues P (fixedQuote P D r B) f = (B f).matrices := by
  letI := (IndependentMarkedDiagram.extraTestScalarMap (T := T) (U.f r)).toAlgebra
  exact funext (fun s => inverseWordsQuote_GL P ((B f).matrices s))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
