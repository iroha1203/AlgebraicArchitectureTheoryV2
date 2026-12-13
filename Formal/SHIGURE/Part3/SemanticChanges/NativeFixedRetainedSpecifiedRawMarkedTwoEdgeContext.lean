import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgeModels
import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeExample
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # Use the actual two-edge presentation in the retained fixed raw family -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory TensorRealization

/-- Use the identity interpretation of the marked theory for every index arrow to build the chosen
family in Setting 7.1. -/
private abbrev idProgram := Specified.Interpretation.id theory

/-- The same ordered theory representatives as the original two-edge example. -/
def chosen : ChosenContextInterpretations ℤ Index where
  presentation _ := theory
  rep _ := idProgram
  unit _ := ⟨Classical.choice (Quotient.exact (show idProgram.program.arrow =
    idProgram.program.arrow from rfl)), rfl, rfl⟩
  composition _ _ := ⟨Classical.choice (Quotient.exact (show idProgram.program.arrow =
    idProgram.program.arrow ≫ idProgram.program.arrow from (Category.comp_id _).symm)), rfl, rfl⟩
  identificationIndex := Empty
  identificationSource a := nomatch a
  identificationTarget a := nomatch a
  identificationLeft a := nomatch a
  identificationRight a := nomatch a
  identification a := nomatch a

/-- Retain the original relation and unary partial as well as the total constant. -/
def context : Specified.Context theory where
  total := {
    selected := theory.totalTheory
    names := ⟨SignatureNames.identity _, Function.injective_id, Function.injective_id,
      Function.injective_id, Function.injective_id, Function.injective_id⟩
    lawName := id
    injectiveLaw := Function.injective_id
    law_eq l := nomatch l }
  relations := Set.univ
  partials := Set.univ
  relationInputs _ s _ := ⟨s, rfl⟩
  partialInputs _ s _ := ⟨s, rfl⟩
  partialOutput p := ⟨(theory.partialArity p.val).output, rfl⟩

/-- The full total context retains each declaration and Law, providing support for the marked
representative in Setting 7.1. -/
private theorem keeps (d : Declaration theory.totalTheory) : d ∈ context.total.kept := by
  cases d with
  | sort s => exact ⟨s, rfl⟩
  | total f => exact ⟨f, rfl⟩
  | quantity q => exact ⟨q, rfl⟩
  | law l => exact ⟨l, rfl⟩

/-- All retained declarations and both actual comparison trees are supported. -/
def contexts : chosen.ContextFamily :=
  ⟨fun _ => context, {
    representative := fun _ => ⟨{
      sorts := fun _ => keeps _
      total := fun _ _ _ => keeps _
      quantity := fun _ _ _ => keeps _
      laws := fun _ _ _ => keeps _ }, fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
    unit := fun _ => ⟨fun _ _ _ => keeps _, fun _ _ _ => keeps _⟩
    composition := fun _ _ => ⟨fun _ _ _ => keeps _, fun _ _ _ => keeps _⟩
    identificationLeft a := nomatch a
    identificationRight a := nomatch a
    identification a := nomatch a }⟩

/-- The original shared signature and its fixed primitive are unchanged. -/
abbrev sharedNames (_ : Index) :
    Subsignature NativeGateExamples.fixedSignature theory.signature := keptNames

/-- The shared original comparison is supported by the retained native presentation. -/
theorem sharedTrees {i l : Index} (f : i ⟶ l) :
    ComparisonSupported (kept f)
      (RetainedPointwise.Specified.RawPullbacks.rawContext (sharedNames i) (contexts.val i)).total
      (contexts.val l).total :=
  ⟨fun _ _ _ => keeps _, fun _ _ _ => keeps _⟩

/-- Restrict the actual fixed source object and its actual maps using the owning retained functor. -/
def toRetained (R : CommAlgCat.{0} ℤ) :
    FixedModels (P := theory) keptNames R (sharedData R).obj ⥤
      FixedRetained.Models chosen contexts sharedNames R (sharedData R).obj index :=
  RetainedPointwise.Specified.retainedFixedModels
    (K := RawShared.presentation (k := ℤ) NativeGateExamples.fixedSignature)
    (P := theory) keptNames context R (sharedData R).obj

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
