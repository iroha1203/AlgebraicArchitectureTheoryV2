import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

section

/-! # Original CAN1 and native Execution records over a fixed diagram -/

universe u v hv
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The CAN1 evaluation acts on the record entry of the original fixed
fiber, over the actual restriction of the native Execution reader. -/
def originalPolynomialRecordEvaluation {K : Type v} [Category.{hv} K]
    (ι : K ⥤ P.shape.Execution)
    (fixed : K ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) :
    OriginalDiagramRecordFiber ι fixed (originalPolynomialSyntaxRecords P) ⥤
      OriginalDiagramRecordFiber ι fixed (originalPolynomialExecutionRecords P) :=
  candidateEndpointComparison (wholeDiagramEvaluationEquivalence P)
    (originalPolynomialExecutionRecords P ⋙ diagramRestriction ι) (Core.mk fixed)

/-- An independent original record generates its own CAN1 quote over the
entire original Execution diagram, with the fixed identification. -/
def originalPolynomialQuotedRecord (D : SemanticDiagram P R) :
    OriginalDiagramRecordFiber (𝟭 P.shape.Execution) (originalPolynomialExecutionDiagram P D)
      (originalPolynomialSyntaxRecords P) :=
  ⟨wholeDiagramSyntaxObject P D.toCandidate, Discrete.mk PUnit.unit,
    (diagramRestriction (𝟭 P.shape.Execution)).mapIso
      (eqToIso (originalPolynomialSyntaxRecords_quote P D)) ≪≫
        Core.isoMk (Functor.leftUnitor (originalPolynomialExecutionDiagram P D))⟩

/-- The quote retained in the original fixed record evaluates to the entire
independent input, including its original parameters and fixed data. -/
theorem originalPolynomialQuotedRecord_evaluation (D : SemanticDiagram P R) :
    (wholeDiagramEvaluation P).obj (originalPolynomialQuotedRecord P D).fst = D :=
  wholeDiagramSyntaxObject_toCandidate P D

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Pull an evaluation fiber back along its record functor -/

universe x hx y hy e
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

variable {X : Type x} [Groupoid.{hx} X] {Y : Type y} [Groupoid.{hy} Y] {E : Type e}
  (L : X ⥤ Y) (evaluation : Y ⥤ Discrete E) (V : Set E)

/-- Transport the original record leg by strict precomposition, keeping
the evaluation and subset legs at identity. -/
def evaluatedPrecompose : EvaluatedFiber (L ⋙ evaluation) V ⥤ EvaluatedFiber evaluation V :=
  pullbackMap
    (F := L ⋙ evaluation) (F' := evaluation)
    (G := Discrete.functor (fun v : V => Discrete.mk v.val))
    (G' := Discrete.functor (fun v : V => Discrete.mk v.val))
    L (𝟭 (Discrete E)) (𝟭 (Discrete V)) (Iso.refl _) (Iso.refl _)

/-- Keeping the subset leg at identity reads the same value and membership
witness for each original record. -/
theorem evaluatedPrecompose_witness (p : EvaluatedFiber (L ⋙ evaluation) V) :
    ((evaluatedPrecompose L evaluation V).obj p).snd = p.snd := rfl

end SHIGURE.ConstrainedChanges
end

end

section

/-! # CAN1 comparison on the original evaluation fibers -/

universe u v hv ev
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) {K : Type v} [Category.{hv} K]
  (ι : K ⥤ P.shape.Execution)
  (fixed : K ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))
  {E : Type ev}
  (evaluation :
    OriginalDiagramRecordFiber ι fixed (originalPolynomialExecutionRecords P) ⥤ Discrete E)
  (V : Set E)

/-- Pull back the original fixed-identification evaluation along the
checked CAN1 record functor and keep the original evaluation witness. -/
def originalPolynomialEvaluatedComparison :=
  evaluatedPrecompose
    (X := OriginalDiagramRecordFiber ι fixed (originalPolynomialSyntaxRecords P))
    (Y := OriginalDiagramRecordFiber ι fixed (originalPolynomialExecutionRecords P))
    (originalPolynomialRecordEvaluation P ι fixed) evaluation V

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Evaluate fixed records after the original whole comparison -/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

/-- An original whole-record equivalence gives the evaluated fixed-fiber
equivalence by retaining the same evaluation value and its witness. -/
def evaluatedCandidateEquivalence
    {X Y M : Type*} [Groupoid X] [Groupoid Y] [Category M]
    (e : X ≌ Y) (F : Y ⥤ M) (a : M)
    {E : Type*} (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E) :
    EvaluatedFiber (candidateEndpointComparison e F a ⋙ evaluation) V ≌
      EvaluatedFiber evaluation V := by
  let comparison := evaluatedPrecompose (candidateEndpointComparison e F a) evaluation V
  letI : comparison.IsEquivalence := candidateConditionalComparison_isEquivalence e F a evaluation V
  exact comparison.asEquivalence

end SHIGURE.ConstrainedChanges

end

section

/-! # CAN1 recovery of original fixed Execution records with evaluation -/

universe u v hv ev
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) {K : Type v} [Category.{hv} K]
  (ι : K ⥤ P.shape.Execution)
  (fixed : K ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))
  {E : Type ev}
  (evaluation :
    OriginalDiagramRecordFiber ι fixed (originalPolynomialExecutionRecords P) ⥤ Discrete E)
  (V : Set E)

/-- CAN1 recovers every native original fixed record satisfying the given
evaluation and every comparison preserving that condition. -/
def originalPolynomialEvaluatedEquivalence :=
  evaluatedCandidateEquivalence (wholeDiagramEvaluationEquivalence P)
    (originalPolynomialExecutionRecords P ⋙ diagramRestriction ι) (Core.mk fixed) evaluation V

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end
