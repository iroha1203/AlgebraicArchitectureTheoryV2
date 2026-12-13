import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPinValues
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedMarkedExecution

/-! # The indexed groupoid of independently specified original marked diagrams -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalDiagramIndex P S same)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})

/-- Align the independent readings by the given shape equalities to construct their named maps in
Definition 8.5. -/
private abbrev independent := ofIndependentDiagrams (alignment := same) read

/-- Retrieve a labelled diagram together with its relation proof to define all four types of pins in
Definition 8.5. -/
private abbrev dataAt (D : Σ i, O i) := read D.1 D.2

/-- Use the index action's rank preservation to name the independent shared source frames of
Definition 8.5. -/
private def independentSharedSourcePins : NamedPins (independent (same := same) read) :=
  fromRankedPins (fun v => J.sharedSource.toRankedLabels J.rank_map v)
    (fun D => independentSharedSourcePin (same D.1) (dataAt read D).val (dataAt read D).property)

/-- Record each shared target frame under its translated rank label for the comparison equations of
Definition 8.5. -/
private def independentSharedTargetPins : NamedPins (independent (same := same) read) :=
  fromRankedPins (fun v => J.sharedTarget.toRankedLabels J.rank_map v)
    (fun D => independentSharedTargetPin (same D.1) (dataAt read D).val (dataAt read D).property)

/-- Turn the supplied fixed identifications into named maps using the rank-preserving index action
of Definition 8.5. -/
private def independentFixedPins : NamedPins (independent (same := same) read) :=
  fromRankedPins (fun v => J.fixed.toRankedLabels J.rank_map v)
    (fun D => independentFixedPin (same D.1) (dataAt read D).val (dataAt read D).property)

/-- Encode retained parameters as columns with rank-one domain under the parameter name action of
Definition 8.5. -/
private def independentParameterPins : NamedPins (independent (same := same) read) :=
  fromRankedPins (fun v => ⟨J.parameter.toFunctor v, fun _ _ => 1, fun _ _ => rfl⟩)
    (fun D => independentParameterPin (same D.1) (dataAt read D).val (dataAt read D).property)

/-- Retain the original action on names and their prescribed ranks. Each
value uses the corresponding independent original mark, even when several
fixed names have the same ambient sort. -/
def independentNamedPins : NamedPins (independent (same := same) read) :=
  combinePins (independentSharedSourcePins J read)
    (combinePins (independentSharedTargetPins J read)
      (combinePins (independentFixedPins J read) (independentParameterPins J read)))

/-- Every original named declaration has precisely its given sort action
under the original index. No comparison existence is required. -/
theorem independentNamedPins_respectsIndex :
    PinsRespectIndex J.theory (independentNamedPins J read) := by
  apply combinePins_respectsIndex
  · exact fromRankedPins_respectsIndex (N := independent (same := same) read) J.theory
      (fun v => J.sharedSource.toRankedLabels J.rank_map v)
      (fun D => independentSharedSourcePin (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun i v => sharedSourceSort (P i) S (same i) v)
      (fun D => independentSharedSourcePin_position (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun {_ _} f v p => J.sharedSource.sort_map f v p)
  apply combinePins_respectsIndex
  · exact fromRankedPins_respectsIndex (N := independent (same := same) read) J.theory
      (fun v => J.sharedTarget.toRankedLabels J.rank_map v)
      (fun D => independentSharedTargetPin (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun i v => sharedTargetSort (P i) S (same i) v)
      (fun D => independentSharedTargetPin_position (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun {_ _} f v p => J.sharedTarget.sort_map f v p)
  apply combinePins_respectsIndex
  · exact fromRankedPins_respectsIndex (N := independent (same := same) read) J.theory
      (fun v => J.fixed.toRankedLabels J.rank_map v)
      (fun D => independentFixedPin (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun i v => fixedSort (P i) S (same i) v)
      (fun D => independentFixedPin_position (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun {_ _} f v p => J.fixed.sort_map f v p)
  · exact fromRankedPins_respectsIndex (N := independent (same := same) read) J.theory
      (fun v => ⟨J.parameter.toFunctor v, fun _ _ => 1, fun _ _ => rfl⟩)
      (fun D => independentParameterPin (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun i v => parameterSort (P i) S (same i) v)
      (fun D => independentParameterPin_position (same D.1) (dataAt read D).val (dataAt read D).property)
      (fun {_ _} f v p => J.parameter.sort_map f v p)

/-- The existing native groupoid of all whole original comparisons, with
all original marks preserved, on the independent objects themselves. -/
def independentMarkedGroupoid :=
  markedGroupoid (independent (same := same) read) J.theory (independentNamedPins J read)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
