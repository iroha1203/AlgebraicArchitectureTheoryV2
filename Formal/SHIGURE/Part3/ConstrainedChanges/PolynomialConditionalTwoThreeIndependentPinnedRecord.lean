import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentGatedRecord
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndependentFixedProbeReadout

/-! # The original named state column of the admitted collapse record -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialSupportedTerminals
open PolynomialCandidateIndexedExecution PolynomialCandidatePointPairwise
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples
open PolynomialCandidatePointPairwise.RawPairwiseGL

attribute [local instance] chartNativeGroupoid

/-- In Construction 8.8, independentFixedRelEmpty rules out relations on the fixed state
signature when reading the named column from the marked record. -/
local instance (b : stateSpec.FixedBlock) : IsEmpty (stateSpec.fixedSignature b).emptyTheory.signature.Rel :=
  independentFixedRelEmpty stateSpec b

/-- For the same fixed column of Construction 8.8, independentFixedPartialEmpty supplies
the absence of partial operations required for the fixed frame. -/
local instance (b : stateSpec.FixedBlock) : IsEmpty (stateSpec.fixedSignature b).emptyTheory.signature.Partial :=
  independentFixedPartialEmpty stateSpec b

/-- Select the collapse source for the fixed state label in the source fiber of Construction 8.8. -/
private abbrev stateVertex := markedIndexedEndpointVertex collapseEdge .source
/-- Take points from the free line at the native source to identify the marked state column in
Construction 8.8. -/
private abbrev chartPoint (i : Fin 2) :=
  PolynomialCandidateNativePins.Points (Marked.freeModuleSheaf (localCover.X i) 1) (chartNativeSource i)

/-- Use the record's fixed equation at rank one to identify the named column with the state frame
for Construction 8.8. -/
private theorem chartFixedComposite (i : Fin 2) :
    (freeRankIso (localCover.X i) (show (1 : ℕ) = 1 from rfl)).hom ≫
      (originalFixedFrame (P := stateSpec) (T := chartBase i) () ()).hom ≫
      (((chartRecord i).fixedMark ()).onSort ()).hom = (chartStateFrame i).hom := by
  simpa only [freeRankIso, eqToIso_refl, Iso.refl_symm, Iso.refl_hom, Category.id_comp] using
    chartRecord_fixed i () ()

/-- Without indexing, the original fixed mark reads the specified state frame. -/
private theorem chartDirectFixedPin (i : Fin 2) :
    (independentFixedPin (rfl : stateSpec.shape = stateSpec.shape)
      (chartRecord i) (chartRecord_law i) stateVertex (stateLabel (Discrete.mk ())) : chartPoint i) =
      ⟨SortName.state, (chartStateFrame i).hom⟩ :=
  congrArg (fun h : Marked.freeModuleSheaf (localCover.X i) 1 ⟶ (localModel i).str.carrier SortName.state =>
    (⟨SortName.state, h⟩ : chartPoint i)) (chartFixedComposite i)

/-- The selected independent fixed name at the original source reads the
original state frame and its literal sort label. -/
theorem chartNamedFixedPin (i : Fin 2) :
    (independentNamedPins chartIndex
      (readIndependentLawfulObjects (P := fun _ : ChartIndex => stateSpec) (chartBase i))).pin
      (chartAdmittedRecord i).obj 1 stateVertex
      (independentFixedProbeName chartIndex
        (readIndependentLawfulObjects (P := fun _ : ChartIndex => stateSpec) (chartBase i))
        stateVertex (stateLabel (Discrete.mk ())) rfl) =
      ⟨SortName.state, (chartStateFrame i).hom⟩ :=
  (independentFixedProbeName_pin chartIndex
    (readIndependentLawfulObjects (P := fun _ : ChartIndex => stateSpec) (chartBase i))
    stateVertex (chartAdmittedRecord i).obj (stateLabel (Discrete.mk ()))).trans (chartDirectFixedPin i)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
