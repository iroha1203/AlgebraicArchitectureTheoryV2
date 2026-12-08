import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedMarkedExecution

/-! # The original fixed names provide full pins for endpoint probes -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise

section FixedPin

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {Q : FiniteDiagramPresentation.{u}} (same : P.shape = Q)
    {T : Over (Spec (.of k))} {C : FppfCover.{u,u} T.left} (D : RawPairwiseGL P T C)
    (z : Q.Vertex) (p : FixedNames P Q same z)

/-- A fixed pin is the original fixed frame followed by the original
descended fixed mark. Both components are isomorphisms. -/
theorem fixedPinValue_isIso : IsIso (fixedPinValue same D z p).2 := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst z
  change IsIso ((RawPairwiseGL.freeRankIso T.left (P.fixedRanks b s).symm).hom ≫
    D.originalFixedComparisonPin b s)
  unfold RawPairwiseGL.originalFixedComparisonPin
  infer_instance

end FixedPin

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = Q} (J : OriginalDiagramIndex P Q same)
    (T : Over (Spec (.of k))) (z : Q.Vertex)

/-- The original fixed labels at this vertex with their prescribed ranks
and action along the original index. -/
abbrev originalFixedProbeLabels := J.fixed.toRankedLabels J.rank_map z

/-- Select the fixed branch in the existing family of original names,
retaining its original rank. -/
def originalFixedProbeName {i : I} {n : ℕ}
    (p : ((originalFixedProbeLabels J z).labels.obj i)) (arity : (originalFixedProbeLabels J z).rank i p = n) :
    ((originalNamedPins J T).names n z).obj i :=
  .inr (.inr (.inl ⟨p, arity⟩))

/-- The original name action on a fixed probe is the existing fixed label
action, with its existing rank equality. -/
theorem originalFixedProbeName_map {i j : I} {n : ℕ} (f : i ⟶ j)
    (p : ((originalFixedProbeLabels J z).labels.obj i)) (arity : (originalFixedProbeLabels J z).rank i p = n) :
    ((originalNamedPins J T).names n z).map f (originalFixedProbeName J T z p arity) =
      originalFixedProbeName J T z ((originalFixedProbeLabels J z).labels.map f p)
        (((originalFixedProbeLabels J z).rank_map f p).trans arity) :=
  rfl

/-- The same original fixed name of the same arity gives the same bundled
name even when the rank equality was obtained in a different way. -/
theorem originalFixedProbeName_congr {i : I} {n : ℕ}
    {p q : ((originalFixedProbeLabels J z).labels.obj i)}
    (hp : (originalFixedProbeLabels J z).rank i p = n)
    (hq : (originalFixedProbeLabels J z).rank i q = n) (sameLabel : p = q) :
    originalFixedProbeName J T z p hp = originalFixedProbeName J T z q hq := by
  subst q
  rfl

/-- The chosen original fixed name always gives a full pin. This
discharges the full-frame input of the indexed endpoint evaluator. -/
theorem originalFixedProbeName_full
    (D : Σ i, Σ C : FppfCover.{u,u} T.left, RawPairwiseGL (P i) T C)
    {n : ℕ} (p : ((originalFixedProbeLabels J z).labels.obj D.1))
    (arity : (originalFixedProbeLabels J z).rank D.1 p = n) :
    IsIso ((originalNamedPins J T).pin D n z (originalFixedProbeName J T z p arity)).2 := by
  subst n
  exact fixedPinValue_isIso (same D.1) D.2.2 z p

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
