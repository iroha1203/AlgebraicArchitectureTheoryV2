import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalFixedProbeNames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution

/-! # Full fixed probes of independently given indexed marked diagrams -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidatePointPairwise
open PolynomialCandidatePointPairwise.RawPairwiseGL

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

section GivenFixedPin

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
  {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (law : A.OriginalRelations)
  (v : S.Vertex) (p : FixedNames P S same v)

/-- The independent pin is the prescribed free frame followed by the
independently supplied fixed isomorphism. Both arrows are invertible. -/
theorem independentFixedPin_isIso : IsIso (independentFixedPin same A law v p).2 := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst v
  change IsIso ((freeRankIso T.left (P.fixedRanks b s).symm).hom ≫
    (originalFixedFrame (P := P) (T := T) b s).hom ≫ ((A.fixedMark b).onSort s).hom)
  infer_instance

end GivenFixedPin

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
  {T : Over (Spec (.of k))} {O : I → Type w}
  (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
  (v : S.Vertex)

/-- Select the original fixed name in the native independent named pins. -/
def independentFixedProbeName {i : I} {n : ℕ}
    (p : (originalFixedProbeLabels J v).labels.obj i)
    (arity : (originalFixedProbeLabels J v).rank i p = n) :
    ((independentNamedPins J read).names n v).obj i :=
  .inr (.inr (.inl ⟨p, arity⟩))

/-- Following the selected name uses the same original index action. -/
theorem independentFixedProbeName_map {i j : I} {n : ℕ} (f : i ⟶ j)
    (p : (originalFixedProbeLabels J v).labels.obj i)
    (arity : (originalFixedProbeLabels J v).rank i p = n) :
    ((independentNamedPins J read).names n v).map f (independentFixedProbeName J read v p arity) =
      independentFixedProbeName J read v ((originalFixedProbeLabels J v).labels.map f p)
        (((originalFixedProbeLabels J v).rank_map f p).trans arity) :=
  rfl

/-- Equality of the selected original label also identifies its bundled name. -/
theorem independentFixedProbeName_congr {i : I} {n : ℕ}
    {p q : (originalFixedProbeLabels J v).labels.obj i}
    (hp : (originalFixedProbeLabels J v).rank i p = n)
    (hq : (originalFixedProbeLabels J v).rank i q = n) (fixedLabel : p = q) :
    independentFixedProbeName J read v p hp = independentFixedProbeName J read v q hq := by
  subst q
  rfl

/-- The chosen original fixed label yields a full pin of each independent object. -/
theorem independentFixedProbeName_full (D : Σ i, O i) {n : ℕ}
    (p : (originalFixedProbeLabels J v).labels.obj D.1)
    (arity : (originalFixedProbeLabels J v).rank D.1 p = n) :
    IsIso ((independentNamedPins J read).pin D n v (independentFixedProbeName J read v p arity)).2 := by
  subst n
  exact independentFixedPin_isIso (same D.1) (read D.1 D.2).val (read D.1 D.2).property v p

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
