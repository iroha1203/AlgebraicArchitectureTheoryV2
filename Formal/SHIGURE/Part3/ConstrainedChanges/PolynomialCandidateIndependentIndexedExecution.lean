import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedExecution

/-! # The original indexed Execution of independent marked objects -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (law : A.OriginalRelations)

/-- Use the independently given lawful original action on the prescribed
common original shape. In particular this construction does not choose charts. -/
def independentDiagramAtShape :
    S.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics T.left) :=
  (PolynomialCandidateCommonShape.executionOfEq same.symm).functor ⋙ A.originalExecution law

/-- The given independent diagram retains the original vertex theory on the common shape. -/
theorem independentDiagramAtShape_vertexTheory (v : S.Vertex) :
    ((independentDiagramAtShape same A law).obj ((Quotient.functor S.NamedRelation).obj v)).base =
      theoryAtShape P S same v := by
  cases same
  rfl

variable {I : Type u} [Groupoid.{u} I] {D : I → PolynomialDiagramSpec k}
    {alignment : ∀ i, (D i).shape = S} {O : I → Type w}
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (D i) T // A.OriginalRelations})

/-- The existing indexed native class applies to independently specified
objects. The object family may retain further original admissibility proofs. -/
def ofIndependentDiagrams : Diagrams (X := T.left) (P := D) (same := alignment) O where
  diagram i X := independentDiagramAtShape (alignment i) (read i X).val (read i X).property
  vertexTheory i X v := independentDiagramAtShape_vertexTheory (alignment i) (read i X).val (read i X).property v

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
