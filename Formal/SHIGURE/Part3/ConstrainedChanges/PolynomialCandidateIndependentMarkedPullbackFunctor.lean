import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedPullbackComparison

/-! # Functorial coefficient change of the same original marked groupoid

## Implementation notes

For the coefficient change in Theorem 8.6, a label in `O i` names a marked diagram
of Definition 8.5 via `read`. We keep the labels and pull back their readings.
This lets us check the named equations on each transported comparison before
changing the object type. Mapping directly to a new label in `O i` would require
a choice of label for the pulled diagram, which a general reading need not supply.
-/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

/-- Cancel a comparison isomorphism against its inverse after whiskering the identity to prove
functoriality in Theorem 8.6. -/
private theorem whisker_conjugate_refl {A B C : Type*} [Category A] [Category B] [Category C]
    {P : A ⥤ B} {Q : A ⥤ C} (F : B ⥤ C) (e : P ⋙ F ≅ Q) :
    e.symm ≪≫ Functor.isoWhiskerRight (Iso.refl P) F ≪≫ e = Iso.refl Q := by
  apply Iso.ext
  ext a
  simp

/-- Cancel the middle isomorphism between two whiskered comparisons to prove compatibility with
composition in Theorem 8.6. -/
private theorem whisker_conjugate_trans {A B C : Type*} [Category A] [Category B] [Category C]
    {P P' P'' : A ⥤ B} {Q Q' Q'' : A ⥤ C} (F : B ⥤ C)
    (e : P ⋙ F ≅ Q) (e' : P' ⋙ F ≅ Q') (e'' : P'' ⋙ F ≅ Q'')
    (b : P ≅ P') (c : P' ≅ P'') :
    e.symm ≪≫ Functor.isoWhiskerRight (b ≪≫ c) F ≪≫ e'' =
      (e.symm ≪≫ Functor.isoWhiskerRight b F ≪≫ e') ≪≫
        (e'.symm ≪≫ Functor.isoWhiskerRight c F ≪≫ e'') := by
  apply Iso.ext
  ext a
  simp

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalDiagramIndex P S same) (f : U ⟶ T)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})

/-- Use the given lawful readings as the source of the identity and composition tests for
coefficient change in Theorem 8.6. -/
private abbrev sourceRows := ofIndependentDiagrams (alignment := same) read
/-- Keep the same object labels with their pulled readings as the target of the coefficient functor
of Theorem 8.6. -/
private abbrev targetRows :=
  ofIndependentDiagrams (alignment := same) (pullbackIndependentData f read)
/-- Use the execution isomorphism at each label to conjugate the whiskered comparisons in the
functor laws of Theorem 8.6. -/
private abbrev coefficientIso (D : Σ i, O i) :=
  independentPulledExecutionIso (same D.1) f (read D.1 D.2).val (read D.1 D.2).property

/-- Combine the unchanged index with cancellation of the execution isomorphism to prove the identity
law for pullback in Theorem 8.6. -/
private theorem pullbackIndependentComparison_refl (D : Σ i, O i) :
    pullbackIndependentComparison f read J.theory (Comparison.refl (N := sourceRows (same := same) read) (T := J.theory) D) =
      Comparison.refl (N := targetRows (same := same) f read) (T := J.theory) D :=
  Comparison.ext
    (a := pullbackIndependentComparison f read J.theory
      (Comparison.refl (N := sourceRows (same := same) read) (T := J.theory) D))
    (b := Comparison.refl (N := targetRows (same := same) f read) (T := J.theory) D)
    rfl (whisker_conjugate_refl (nativePolynomialPullback f.left) (coefficientIso (same := same) f read D))

/-- Use the common intermediate reading to show pullback preserves composition of indexed
comparisons in Theorem 8.6. -/
private theorem pullbackIndependentComparison_trans {D E F : Σ i, O i}
    (c : Comparison (sourceRows (same := same) read) J.theory D E)
    (d : Comparison (sourceRows (same := same) read) J.theory E F) :
    pullbackIndependentComparison f read J.theory (c.trans d) =
      (pullbackIndependentComparison f read J.theory c).trans (pullbackIndependentComparison f read J.theory d) :=
  Comparison.ext
    (a := pullbackIndependentComparison f read J.theory (c.trans d))
    (b := (pullbackIndependentComparison f read J.theory c).trans (pullbackIndependentComparison f read J.theory d))
    rfl (whisker_conjugate_trans (nativePolynomialPullback f.left)
      (coefficientIso (same := same) f read D) (coefficientIso (same := same) f read E)
      (coefficientIso (same := same) f read F) c.whole d.whole)

/-- Intermediate functor for Theorem 8.6. For any coefficient map `f` and reading
of lawful diagrams, the identity on labels now reads each diagram over `U` via
`pullbackIndependentData f read`. The arrow map transports the whole comparison
and preserves the fixed, shared and parameter marks of Definition 8.5. -/
def pullbackIndependentMarkedFunctor :
    @CategoryTheory.Functor (Σ i, O i) (independentMarkedGroupoid J read).toCategory
      (Σ i, O i) (independentMarkedGroupoid J (pullbackIndependentData f read)).toCategory :=
  @CategoryTheory.Functor.mk (Σ i, O i) (independentMarkedGroupoid J read).toCategory
    (Σ i, O i) (independentMarkedGroupoid J (pullbackIndependentData f read)).toCategory
    id (fun {_ _} c => pullbackIndependentMarkedHom J f read c)
    (fun D => Subtype.ext (pullbackIndependentComparison_refl J f read D))
    (fun {_ _ _} c d => Subtype.ext (pullbackIndependentComparison_trans J f read c.val d.val))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
