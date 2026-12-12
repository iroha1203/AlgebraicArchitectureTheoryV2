import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedLoop

/-! # Nonidentity loops under coherent matrix evaluation

## Implementation notes

Transport along the comparison of functors before applying
faithfulness of the independent marked evaluation.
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

/-- Theorem 8.6 retains nonidentity after a faithful reading of
the given action, including any identified presentation of it. -/
private theorem retainLoop {A B C : Type*} [Category A] [Category B] [Category C]
    (E : B ⥤ C) (faith : E.Faithful) {F H : A ⥤ B} (e : F = H) {D : A} (m : D ⟶ D)
    (h : H.map m ≠ 𝟙 _) : E.map (F.map m) ≠ 𝟙 _ := by
  subst H
  intro eq
  exact h (E.map_injective (eq.trans (E.map_id _).symm))

open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (D : Σ i, RecordedCandidate decl i) (m : RecordedMatrixHom J decl D D)
local notation "d" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J d
local notation "base" => Functor.elementsMk (coefficientDeclarations P) (op U) d
local notation "arrow" => coefficientBaseArrow f decl

/-- The coherent evaluation of Theorem 8.6 detects every loop
whose translation in Definition 8.5 is nonidentity after any
coefficient change, without a flatness hypothesis. -/
theorem coefficientEvaluation_nonidentity (h : m.1 ≠ 𝟙 D.1) :
    letI := M
    letI := N
    ((coefficientEvaluation J).app base).map
      (((coefficientMatrixFamily J).map (arrow).toLoc).toFunctor.map
        (show D ⟶ D from m)) ≠ 𝟙 _ := by
  letI := M
  letI := N
  exact retainLoop ((coefficientEvaluation J).app base)
    (coefficientBaseEvaluation J base).fullyFaithfulFunctor.faithful
    (coefficientMatrixFamily_map J f decl) (show D ⟶ D from m)
    (recordedLoop_nonidentity J f decl D m h)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
