import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateParallelOriginalPathLaw
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeAuthoredProbeCoordinates

/-! # The original parallel collapse along the actual two framed state lines

## Implementation notes

The independent input declares the state line as the fixed rank-one block
so that its original marked column can be followed through the signed
endpoint identification. The parallel collapse supplies the generators,
path relation, and polynomial laws used with this choice of fixed block.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

/-- Fix one sort with no operations or predicates to mark only a state line in the collapse example
of Construction 8.8. -/
private def stateSignature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity f := nomatch f
  relInputs f := nomatch f
  partialArity f := nomatch f
  quantityArity f := nomatch f

/-- Embed the single fixed sort as the state sort of the full model to identify the source column
for Construction 8.8. -/
private def stateNames : Subsignature stateSignature signature :=
  ⟨{ onSort := fun _ => .state
     onTotal := fun f => nomatch f
     onRel := fun f => nomatch f
     onPartial := fun f => nomatch f
     onQuantity := fun f => nomatch f
     totalArity := fun f => nomatch f
     relInputs := fun f => nomatch f
     partialArity := fun f => nomatch f
     quantityArity := fun f => nomatch f },
   ⟨(fun a b _ => Subsingleton.elim (α := Unit) a b),
     (fun f => nomatch f), (fun f => nomatch f), (fun f => nomatch f), (fun f => nomatch f)⟩⟩

/-- Add the actual prescribed original state line at the source vertex.
The two original generators, named path relation, nonlinear primitives,
rank bounds, and Laws are those of the existing collapse example. -/
noncomputable def stateSpec : PolynomialDiagramSpec ℤ :=
  { PolynomialCandidateNativeDescentGate.spec with
    FixedBlock := Unit
    fixedBlockFinite := inferInstance
    fixedVertex := fun _ => .source
    fixedSignature := fun _ => stateSignature
    fixedNames := fun _ => stateNames
    fixedRank := fun _ _ => 1
    fixedRanks := fun _ _ => rfl
    fixedData := fun _ => ⟨(fun f => nomatch f), (fun f => nomatch f)⟩ }

/-- The actual original member D(2) or D(3), with its prescribed structure map. -/
abbrev chartBase (i : Fin 2) : Over (Spec (.of ℤ)) := Over.mk (localCover.f i)

/-- The same actual rank-one frame used in the signed coordinate calculation. -/
def chartStateFrame (i : Fin 2) :
    Marked.freeModuleSheaf (localCover.X i) 1 ≅ (localUnframed i).str.carrier SortName.state :=
  Marked.Examples.twoThreeRankOneFreeIso (localCover.X i) ≪≫ (unitModulePullbackIso (localCover.f i)).symm

/-- The state-only signature has no relations, allowing the fixed source model used in Construction
8.8. -/
private theorem fixedRelEmpty (b : stateSpec.FixedBlock) :
    IsEmpty (stateSpec.fixedSignature b).emptyTheory.signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- The state-only signature has no partial operations, so the Construction 8.8 fixed identification
uses total polynomial models. -/
private theorem fixedPartialEmpty (b : stateSpec.FixedBlock) :
    IsEmpty (stateSpec.fixedSignature b).emptyTheory.signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

attribute [local instance] fixedRelEmpty fixedPartialEmpty

/-- Compose the inverse prescribed frame with the local state frame to mark the collapse record for
Construction 8.8. -/
private def localFixedMark (i : Fin 2) (b : stateSpec.FixedBlock) :
    SheafPolynomialEndpointIso ((stateSpec.fixedNames b).val.toInterpretation
      (T := stateSpec.theory (stateSpec.fixedVertex b)))
      (originalFixedSource stateSpec (chartBase i) b) (localModel i) where
  onSort s := (originalFixedFrame (P := stateSpec) (T := chartBase i) b s).symm ≪≫ chartStateFrame i
  preserves _ _ :=
    ⟨(fun f => nomatch f), (fun f => nomatch f), (fun p => nomatch p),
      (fun p => nomatch p), (fun q => nomatch q)⟩

/-- Empty shared-sort sets at both ends discharge the shared frame obligations of the Construction
8.8 collapse record. -/
private theorem noShared (v : stateSpec.shape.Vertex) (s : (stateSpec.signature v).SortType) :
    ¬ IsOriginalSharedSort stateSpec v s := by
  rintro (⟨p, _⟩ | ⟨p, _⟩)
  · exact Set.notMem_empty _ p.2.property
  · exact Set.notMem_empty _ p.2.property

/-- Original independent input on the actual member, before any conditional gate. -/
noncomputable def chartRecord (i : Fin 2) : IndependentMarkedDiagram stateSpec (chartBase i) where
  model _ := localModel i
  edge _ := localPrimitiveChange i
  fixedMark := localFixedMark i
  sharedFrame v s h := (noShared v s h).elim
  sharedComm _ s h := (Set.notMem_empty s h).elim
  parameter p := nomatch p

/-- Both actual primitive collapse generators satisfy their original named relation. -/
theorem chartRecord_law (i : Fin 2) : (chartRecord i).OriginalRelations :=
  PolynomialCandidateNativeDescentGate.namedParallelPaths_of_equal_generators (chartRecord i).originalEdges rfl

/-- The prescribed fixed frame gives exactly the original state's drawn-out column. -/
theorem chartRecord_fixed (i : Fin 2) (b : stateSpec.FixedBlock)
    (s : (stateSpec.fixedSignature b).SortType) :
    (originalFixedFrame (P := stateSpec) (T := chartBase i) b s).hom ≫
      (((chartRecord i).fixedMark b).onSort s).hom = (chartStateFrame i).hom := by
  change (originalFixedFrame (P := stateSpec) (T := chartBase i) b s).hom ≫
      ((originalFixedFrame (P := stateSpec) (T := chartBase i) b s).symm ≪≫ chartStateFrame i).hom = _
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
