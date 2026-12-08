import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedPullbackComparison

/-! # Functorial coefficient change of the same original marked groupoid -/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

private theorem whisker_conjugate_refl {A B C : Type*} [Category A] [Category B] [Category C]
    {P : A ⥤ B} {Q : A ⥤ C} (F : B ⥤ C) (e : P ⋙ F ≅ Q) :
    e.symm ≪≫ Functor.isoWhiskerRight (Iso.refl P) F ≪≫ e = Iso.refl Q := by
  apply Iso.ext
  ext a
  simp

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

private abbrev sourceRows := ofIndependentDiagrams (alignment := same) read
private abbrev targetRows :=
  ofIndependentDiagrams (alignment := same) (pullbackIndependentData f read)
private abbrev coefficientIso (D : Σ i, O i) :=
  independentPulledExecutionIso (same D.1) f (read D.1 D.2).val (read D.1 D.2).property

private theorem pullbackIndependentComparison_refl (D : Σ i, O i) :
    pullbackIndependentComparison f read J.theory (Comparison.refl (N := sourceRows (same := same) read) (T := J.theory) D) =
      Comparison.refl (N := targetRows (same := same) f read) (T := J.theory) D :=
  Comparison.ext
    (a := pullbackIndependentComparison f read J.theory
      (Comparison.refl (N := sourceRows (same := same) read) (T := J.theory) D))
    (b := Comparison.refl (N := targetRows (same := same) f read) (T := J.theory) D)
    rfl (whisker_conjugate_refl (nativePolynomialPullback f.left) (coefficientIso (same := same) f read D))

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

/-- Pullback is a functor on the original marked groupoid and retains all
original fixed, shared and parameter marks on each underlying whole arrow. -/
def pullbackIndependentMarkedFunctor :
    @CategoryTheory.Functor (Σ i, O i) (independentMarkedGroupoid J read).toCategory
      (Σ i, O i) (independentMarkedGroupoid J (pullbackIndependentData f read)).toCategory :=
  @CategoryTheory.Functor.mk (Σ i, O i) (independentMarkedGroupoid J read).toCategory
    (Σ i, O i) (independentMarkedGroupoid J (pullbackIndependentData f read)).toCategory
    id (fun {_ _} c => pullbackIndependentMarkedHom J f read c)
    (fun D => Subtype.ext (pullbackIndependentComparison_refl J f read D))
    (fun {_ _ _} c d => Subtype.ext (pullbackIndependentComparison_trans J f read c.val d.val))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
