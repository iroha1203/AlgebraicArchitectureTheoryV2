import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution

/-! # Arbitrary coefficient change of all original marked comparisons -/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalDiagramIndex P S same) (f : U ⟶ T)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})

/-- Use the original readings to state the hypothesis that a comparison preserves the names of
Definition 8.5. -/
private abbrev originalRows := ofIndependentDiagrams (alignment := same) read
/-- Read the same labels after arbitrary coefficient change to state preservation of the pulled
names in Theorem 8.6. -/
private abbrev pulledRows :=
  ofIndependentDiagrams (alignment := same) (pullbackIndependentData f read)

/-- Evaluate the coefficient isomorphism at the name's quotient vertex for the preservation proof in
Theorem 8.6. -/
private abbrev vertex (v : S.Vertex) := (Quotient.functor S.NamedRelation).obj v

/-- Use the execution isomorphism from the given relations to transport each pulled pin along the
whole comparison in Theorem 8.6. -/
private abbrev coeffIso (D : Σ i, O i) :=
  independentPulledExecutionIso (same D.1) f (read D.1 D.2).val (read D.1 D.2).property

/-- Every original named mark reads a genuinely pulled column under the
same comparison as the original Execution, at all arities and vertices. -/
theorem independentNamedPins_pullback (D : Σ i, O i) (n : ℕ) (v : S.Vertex)
    (p : ((independentNamedPins J read).names n v).obj D.1) :
    map (Marked.freeModuleSheaf U.left n) ((coeffIso (same := same) f read D).hom.app (vertex v))
        (pullbackPoint f.left n ((independentNamedPins J read).pin D n v p)) =
      (independentNamedPins J (pullbackIndependentData f read)).pin D n v p := by
  apply independentPulledExecutionIso_pin_of_heq (same D.1) f (read D.1 D.2).val
    (read D.1 D.2).property v n
  rcases p with p | p | p | p
  · rcases p with ⟨p, arity⟩
    subst n
    exact independentSharedSourcePin_pullback_heq (same D.1) f
      (read D.1 D.2).val (read D.1 D.2).property v p
  · rcases p with ⟨p, arity⟩
    subst n
    exact independentSharedTargetPin_pullback_heq (same D.1) f
      (read D.1 D.2).val (read D.1 D.2).property v p
  · rcases p with ⟨p, arity⟩
    subst n
    exact independentFixedPin_pullback_heq (same D.1) f
      (read D.1 D.2).val (read D.1 D.2).property v p
  · rcases p with ⟨p, arity⟩
    subst n
    exact independentParameterPin_pullback_heq (same D.1) f
      (read D.1 D.2).val (read D.1 D.2).property v p

/-- Each of the original named equations is preserved by the same
pulled whole comparison, with the unchanged original index action. -/
theorem pullbackIndependentComparison_preservesNamedPins {D E : Σ i, O i}
    (c : Comparison (originalRows (same := same) read) J.theory D E)
    (hc : PreservesNamedPins (originalRows (same := same) read) J.theory (independentNamedPins J read) c) :
    PreservesNamedPins (pulledRows (same := same) f read) J.theory
      (independentNamedPins J (pullbackIndependentData f read))
      (pullbackIndependentComparison f read J.theory c) := by
  intro n v mark
  let F := functor (Marked.freeModuleSheaf U.left n)
  let a := (coeffIso (same := same) f read D).app (vertex v)
  let b := (coeffIso (same := same) f read E).app (vertex v)
  let x := (independentNamedPins J read).pin D n v mark
  let mark' := ((independentNamedPins J read).names n v).map c.index mark
  let y := (independentNamedPins J read).pin E n v mark'
  let H := c.whole.hom.app (vertex v)
  let H' := (nativePolynomialPullback f.left).map H
  change F.map (a.inv ≫ H' ≫ b.hom) ((independentNamedPins J (pullbackIndependentData f read)).pin D n v mark) =
    (independentNamedPins J (pullbackIndependentData f read)).pin E n v mark'
  rw [← independentNamedPins_pullback J f read D n v mark,
    ← independentNamedPins_pullback J f read E n v mark', F.map_comp, F.map_comp]
  change F.map b.hom (F.map H' (F.map a.inv (F.map a.hom (pullbackPoint f.left n x)))) =
    F.map b.hom (pullbackPoint f.left n y)
  have cancels : F.map a.inv (F.map a.hom (pullbackPoint f.left n x)) = pullbackPoint f.left n x :=
    congrFun (F.mapIso a).hom_inv_id (pullbackPoint f.left n x)
  rw [cancels]
  apply congrArg (F.map b.hom)
  exact (pullbackPoint_map f.left n H x).symm.trans (congrArg (pullbackPoint f.left n) (hc n v mark))

/-- Pull back an arbitrary original marked Hom, on all of its unchanged
original independent data. Its full underlying arrow is the pulled
original whole comparison. -/
def pullbackIndependentMarkedHom {D E : Σ i, O i}
    (c : @Quiver.Hom _ (independentMarkedGroupoid J read).toCategory.toCategoryStruct.toQuiver D E) :
    @Quiver.Hom _
      (independentMarkedGroupoid J (pullbackIndependentData f read)).toCategory.toCategoryStruct.toQuiver D E :=
  ⟨pullbackIndependentComparison f read J.theory c.val,
    pullbackIndependentComparison_preservesNamedPins J f read c.val c.property⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
