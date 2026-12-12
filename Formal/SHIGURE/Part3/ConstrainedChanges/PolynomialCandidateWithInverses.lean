import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidateEquivalence

/-! # Independent objects with the complete inverse family

## Implementation notes

Use the original marked comparisons over every translation.
The existence of allowed presentations does not impose the
extra conditions. Recover these from the records themselves.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

/-- Theorem 8.6. A lawful independent diagram with locally
realizable fixed coordinates and records on all allowed tests. -/
abbrev WithInverses (i : I) :=
  Σ A : {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations},
    {_w : A.val.InverseFamily (decl i) // ∃ (U : Scheme.AffineOpenCover.{u,u} T.left)
        (tests : ∀ r, A.val.OriginalAffineTest (U.f r)),
      ∀ r, OriginalAffineTest.Allowed A.val (tests r) (decl i)}

/-- Theorem 8.6. Forget only the family and the realizability
proof, keeping all geometric marks of Definition 8.5. -/
def readWithInverses (i : I) (Y : WithInverses decl i) := Y.1

/-- Theorem 8.6. The allowed cover and the equations in each
record imply admission of the underlying independent object. -/
theorem readWithInverses_admits (i : I) (Y : WithInverses decl i) :
    (readWithInverses decl i Y).val.admitsMarkedAtlas (decl i) := by
  obtain ⟨U, tests, allowed⟩ := Y.2.property
  refine ⟨U, tests, fun r => ⟨allowed r, ?_⟩⟩
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  exact (Y.2.val (U.X r) (U.f r) (tests r) (allowed r)).conditions

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
