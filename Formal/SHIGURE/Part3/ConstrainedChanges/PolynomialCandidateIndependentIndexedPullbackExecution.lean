import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPullbackExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedExecution

/-! # Whole coefficient comparison on the original indexed Execution -/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
    {T U : Over (Spec (.of k))} (f : U ⟶ T) (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations)

/-- The whole original action over the common shape is compared by the
original bounded pullback components, keeping the same original index. -/
def independentPulledExecutionIso :
    independentDiagramAtShape same A law ⋙ nativePolynomialPullback f.left ≅
      independentDiagramAtShape same (A.pullback f) (A.pullbackOriginalRelations f law) :=
  Functor.isoWhiskerLeft (PolynomialCandidateCommonShape.executionOfEq same.symm).functor
    (A.pullbackOriginalExecutionIso f law)

/-- The original bounded model in each theory fiber is transported along the given
bounded-pullback object equality. -/
theorem boundedPullbackVertexIso_eqToIso {X Y : Scheme.{u}}
    (g : Y ⟶ X) {B : PolynomialTheory.{u}} {n : B.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds B.obj.signature}
    (M : SheafPolynomialModel X B.obj n d) :
    boundedPullbackVertexIso (S := B) g M =
      eqToIso (congrArg (sheafPolynomialFixedInclusion Y B).obj
        (LocallyFreePolynomialModels.pullback_ofBounded (T := B.obj) g M)) :=
  eqToIso_map _ _

/-- Each coefficient comparison component is exactly a transport along
the bounded-model object equality of the same original native object. -/
theorem independentPulledExecutionIso_component_eqToIso (v : S.Vertex) :
    ∃ h : ((independentDiagramAtShape same A law ⋙ nativePolynomialPullback f.left).obj
        ((Quotient.functor S.NamedRelation).obj v)) =
      ((independentDiagramAtShape same (A.pullback f) (A.pullbackOriginalRelations f law)).obj
        ((Quotient.functor S.NamedRelation).obj v)),
      (independentPulledExecutionIso same f A law).app ((Quotient.functor S.NamedRelation).obj v) =
        eqToIso h := by
  cases same
  exact ⟨_, boundedPullbackVertexIso_eqToIso (B := polynomialCandidateVertexTheory P v)
    f.left (A.model v)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
