import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedEvaluationStrong
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedIndex

/-! # Detecting nonidentity translations after coefficient change

## Implementation notes

Use the equality of functors on a canonical arrow before
evaluating in the independent comparison groupoid.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

open Opposite NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)

open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (D : Σ i, RecordedCandidate decl i) (m : RecordedMatrixHom J decl D D)
local notation "d" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J d

/-- A translated loop in Theorem 8.6 cannot turn into an identity
under re-extraction when the original translation is nonidentity. -/
theorem recordedLoop_nonidentity (h : m.1 ≠ 𝟙 D.1) :
    letI := M
    letI := N
    (coefficientRecorded J f decl).map (show D ⟶ D from m) ≠ 𝟙 _ := by
  letI := M
  letI := N
  letI := independentLawfulGroupoid J U
  let X := coefficientRecordedFamily f decl D
  let e := recordedMatrixLocusEquivalence J d
  intro he
  have r := recordedMatrixLocus_index J d X X (coefficientRecordedArrow J f decl D D m)
  have he' := (congrArg (fun t : X ⟶ X => e.functor.map t) he).trans (e.functor.map_id X)
  have s := congrArg (fun t : e.functor.obj X ⟶ e.functor.obj X => t.hom.val.index) he'
  exact h ((coefficientRecorded_index J f decl D D m).symm.trans (r.symm.trans s))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
