import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAssembleWords

/-! # Changing an actual inverse input in the local grammar

## Implementation notes

Keep all polynomials, matrix entries and both named matrix
tables. Only the supplied inverse leaves are replaced.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open SchemeDescent AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

open IndependentMarkedDiagram PolynomialCandidatePointPairwise
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}
    (decl : OriginalExtraCoordinates P T)

/-- Definition 8.5. These expressions are still individually
defined even if the supplied scalars are not inverses. -/
def withInverseInputs (C : MarkedAffineCandidate P T) (t : ∀ r : C.U.I₀, P.UnitName → C.U.X r) :
    BoundedWords P T :=
  ⟨⟨transitions C, fun r =>
    letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
    ⟨chartQuote (R := C.U.X r) P (C.D.core r) (t r), fixedQuote P C.D r (C.arrays r)⟩⟩,
    fun r => by
      letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
      exact chartQuote_bounded P (C.D.core r) (t r)⟩

/-- Theorem 8.6. The domain of assembly rejects a zero inverse
at any given unit on any nontrivial member of the cover. -/
theorem zeroInverse_rejected (C : MarkedAffineCandidate P T)
    (t : ∀ r : C.U.I₀, P.UnitName → C.U.X r)
    (r : C.U.I₀) [Nontrivial (C.U.X r)] (j : P.UnitName) (hz : t r j = 0) :
    ¬ AssemblyChecks decl (wordEntries (withInverseInputs C t)) := by
  intro h
  letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
  have eq := (h.1 r).2.1 j
  have z : ((wordEntries (withInverseInputs C t)).2 r).2.1 j = 0 :=
    (congrFun (chartQuote_inverse P (C.D.core r) (t r)) j).trans hz
  rw [z, zero_mul] at eq
  exact (zero_ne_one : (0 : C.U.X r) ≠ 1) eq

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
