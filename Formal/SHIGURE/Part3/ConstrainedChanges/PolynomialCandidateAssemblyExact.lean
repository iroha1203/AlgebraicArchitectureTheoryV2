import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAssemblyChecks

/-! # Exact domain of the marked local assembly

## Implementation notes

The conditions use the independently evaluated entries. Assemble
the actual record only after the tests succeed.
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

/-- Theorem 8.6. The vertex coefficient readout
does not impose any additional equation on the original array. -/
theorem recordedEntries_checks (X : Σ C : MarkedAffineCandidate P T, C.Records decl) :
    AssemblyChecks decl (recordedEntries decl X) := by
  refine ⟨?_, X.1.D.core, fun _ => rfl, X.1.D.model_eq, X.1.overlap, X.1.arrays,
    fun _ _ => rfl, X.1.fixed, X.1.common, X.1.sections⟩
  intro r
  letI : Algebra k (X.1.U.X r) := (extraTestScalarMap (T := T) (X.1.U.f r)).toAlgebra
  exact ⟨(X.2 r).val.equation, (X.2 r).val.inverse_mul, (X.2 r).property⟩

/-- Theorem 8.6. Every successful assembly returns a candidate
with precisely the input arrays, including the chosen inverses. -/
theorem AssemblyChecks.realize (x : FramedEntries P T) (h : AssemblyChecks decl x) :
    ∃ X, recordedEntries decl X = x := by
  obtain ⟨d, v⟩ := x
  obtain ⟨tests, core, same, eq, overlap, A, gl, fixed, common, sections⟩ := h
  let D : ExplicitAffineAtlas P d.U := ⟨core, d.vertex, d.frame, eq⟩
  let C : MarkedAffineCandidate P T := ⟨d.U, D, overlap, A, fixed, common, sections⟩
  let t : C.Records decl := by
    intro r
    letI : Algebra k (d.U.X r) := (extraTestScalarMap (T := T) (d.U.f r)).toAlgebra
    have e : (C.D.core r).data = (v r).1 := same r
    refine ⟨⟨?_, (v r).2.1, ?_⟩, ?_⟩
    · rw [e]
      exact (tests r).1
    · rw [e]
      exact (tests r).2.1
    · rw [e]
      exact (tests r).2.2
  refine ⟨⟨C, t⟩, ?_⟩
  apply congrArg (Sigma.mk d)
  funext r
  exact Prod.ext (same r) (Prod.ext rfl (funext (gl r)))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
