import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialEvaluatedRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramRecordEquivalence

section

/-! # Actual finite polynomial strict displays with the original evaluation -/

universe u v hv ev
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
attribute [local instance] strictExpandedDiagramRecordsGroupoid

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) {K : Type v} [Category.{hv} K]
  (ι : K ⥤ P.shape.Execution)
  (fixed : K ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))
  {E : Type ev}
  (evaluation :
    OriginalDiagramRecordFiber ι fixed (originalPolynomialExecutionRecords P) ⥤ Discrete E)
  (V : Set E) (hinj : Function.Injective ι.obj)

/-- Recover every native strict H/V display from actual CAN1 arithmetic
syntax through the original fixed record and the genuine Execution reader. -/
def originalPolynomialStrictSyntaxNativeEquivalence :=
  (originalEvaluatedDiagramStrictificationEquivalence ι fixed
    (originalPolynomialSyntaxRecords P) hinj
    (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation) V).trans
    ((originalPolynomialEvaluatedEquivalence P ι fixed evaluation V).trans
      (originalEvaluatedDiagramStrictificationEquivalence ι fixed
        (originalPolynomialExecutionRecords P) hinj evaluation V).symm)

/-- The native strict display retains the evaluation of the same original
arithmetic record as the input, with its entire primitive data. -/
theorem originalPolynomialStrictSyntaxNative_record
    (x : EvaluatedFiber
      ((IsStrictExpandedDiagram ι fixed (originalPolynomialSyntaxRecords P)).ι ⋙
        expandedDiagramEvaluation ι fixed (originalPolynomialSyntaxRecords P)
          (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation)) V) :
    ((originalPolynomialStrictSyntaxNativeEquivalence P ι fixed evaluation V hinj).functor.obj
      x).fst.obj.fst = (wholeDiagramEvaluation P).obj x.fst.obj.fst := rfl

/-- The value and membership witness in the original evaluation subset are
read unchanged in the native strict display. -/
theorem originalPolynomialStrictSyntaxNative_witness
    (x : EvaluatedFiber
      ((IsStrictExpandedDiagram ι fixed (originalPolynomialSyntaxRecords P)).ι ⋙
        expandedDiagramEvaluation ι fixed (originalPolynomialSyntaxRecords P)
          (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation)) V) :
    ((originalPolynomialStrictSyntaxNativeEquivalence P ι fixed evaluation V hinj).functor.obj
      x).snd = x.snd := rfl

/-- The generated equivalence recovers the whole comparison Hom, including
the fixed-identification equation and the original evaluation witness. -/
def originalPolynomialStrictSyntaxNativeHomEquiv
    (x y : EvaluatedFiber
      ((IsStrictExpandedDiagram ι fixed (originalPolynomialSyntaxRecords P)).ι ⋙
        expandedDiagramEvaluation ι fixed (originalPolynomialSyntaxRecords P)
          (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation)) V) :
    (x ⟶ y) ≃
      ((originalPolynomialStrictSyntaxNativeEquivalence P ι fixed evaluation V hinj).functor.obj
          x ⟶ (originalPolynomialStrictSyntaxNativeEquivalence P ι fixed
            evaluation V hinj).functor.obj y) :=
  let e := originalPolynomialStrictSyntaxNativeEquivalence P ι fixed evaluation V hinj
  e.fullyFaithfulFunctor.homEquiv

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original comparison readout through the evaluated strict equivalence -/

universe u j hj v hv a ha c hc ev
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
attribute [local instance] strictExpandedDiagramRecordsGroupoid

/-- The native inverse keeps the original comparison field. The existing
strictification theorem removes the identity conjugations in that field. -/
private theorem evaluatedStrictInverse_map_record
    {J : Type j} [Category.{hj} J] {K : Type v} [Category.{hv} K]
    {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
    (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ Core (J ⥤ A))
    (hinj : Function.Injective ι.obj) {E : Type ev}
    (evaluation : OriginalDiagramRecordFiber ι fixed records ⥤ Discrete E) (V : Set E)
    {x y : EvaluatedFiber evaluation V} (f : x ⟶ y) :
    ((originalEvaluatedDiagramStrictificationEquivalence ι fixed records
      hinj evaluation V).inverse.map f).fst.hom.fst = f.fst.fst :=
  (strictifyExpandedDiagramRecords_record ι fixed records hinj
    ((restoreOriginalDiagramRecords ι fixed records).map f.fst)).trans
    (restoreOriginalDiagramRecords_map_record ι fixed records f.fst)

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) {K : Type v} [Category.{hv} K]
  (ι : K ⥤ P.shape.Execution)
  (fixed : K ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))
  {E : Type ev}
  (evaluation :
    OriginalDiagramRecordFiber ι fixed (originalPolynomialExecutionRecords P) ⥤ Discrete E)
  (V : Set E) (hinj : Function.Injective ι.obj)

/-- A strict evaluated comparison keeps the evaluation of its whole
original arithmetic comparison in the recovered native record. -/
theorem originalPolynomialStrictSyntaxNative_map_record
    {x y : EvaluatedFiber
      ((IsStrictExpandedDiagram ι fixed (originalPolynomialSyntaxRecords P)).ι ⋙
        expandedDiagramEvaluation ι fixed (originalPolynomialSyntaxRecords P)
          (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation)) V}
    (f : x ⟶ y) :
    ((originalPolynomialStrictSyntaxNativeEquivalence P ι fixed evaluation V hinj).functor.map
      f).fst.hom.fst = (wholeDiagramEvaluation P).map f.fst.hom.fst :=
  let syntaxReadout := originalEvaluatedDiagramStrictificationEquivalence ι fixed
    (originalPolynomialSyntaxRecords P) hinj
    (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation) V
  let nativeReadout := originalPolynomialEvaluatedEquivalence P ι fixed evaluation V
  (evaluatedStrictInverse_map_record ι fixed (originalPolynomialExecutionRecords P)
    hinj evaluation V (nativeReadout.functor.map (syntaxReadout.functor.map f))).trans
    (congrArg (fun g => (wholeDiagramEvaluation P).map g)
      (originalEvaluatedDiagramStrictification_map_record ι fixed
        (originalPolynomialSyntaxRecords P) hinj
        (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation) V f))

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end
