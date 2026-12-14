import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeAllMarks
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPullbackFixedPin

/-! # Replacing the fixed value of an original name fails after localization -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL IndependentMarkedDiagram

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- In the Definition 8.5 substitution test, each signed fixed signature inherits the diagram's
absence of relations. -/
local instance markedFixedRelEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Rel :=
  diagramFixedRelEmpty b

/-- Use the absence of partial operations in both fixed blocks to compare the substituted marks of
Definition 8.5 as total data. -/
local instance markedFixedPartialEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Partial :=
  diagramFixedPartialEmpty b

/-- Use D(3) to check that a mismatch of fixed values remains detectable after coefficient change in
Theorem 8.6. -/
private abbrev chartBase : Over (Spec (.of ℤ)) := Over.mk three.map
/-- Localize both signed identifications along the same D(3) structure map in the Theorem 8.6 test.
-/
private def chartMap : chartBase ⟶ integral := Over.homMk three.map (Category.comp_id _)

/-- Assign the negative mark to both names while keeping the execution unchanged to test the fixed
equations of Definition 8.5. -/
private def changed : IndependentMarkedDiagram markedSpec integral :=
  { markedDiagram with fixedMark := fun b => by cases b <;> exact markedDiagram.fixedMark .negative }

/-- Pull back the original signed diagram to D(3) as the reference for the Theorem 8.6 column test.
-/
private abbrev originalPulled := markedDiagram.pullback chartMap
/-- Pull back the substituted diagram to D(3) to compare values at the same original name in Theorem
8.6. -/
private abbrev changedPulled := changed.pullback chartMap
/-- Use the prescribed positive block frame as a common source for the two localized columns of
Definition 8.5. -/
private abbrev fixedFrame :=
  (originalFixedFrame (P := markedSpec) (T := chartBase) .positive ()).hom

/-- Read the positive identification in its D(3) frame to establish the reference column for the
Definition 8.5 test. -/
private abbrev originalFixedColumn :=
  fixedFrame ≫ ((originalPulled.fixedMark .positive).onSort ()).hom

/-- Read the replacement in the same positive frame to isolate the effect of changing one value in
Definition 8.5. -/
private abbrev changedFixedColumn :=
  fixedFrame ≫ ((changedPulled.fixedMark .positive).onSort ()).hom

/-- Distinct overlap matrices on D(6) separate the two D(3) marks in the fixed identification test
of Definition 8.5. -/
private theorem pulledFixedMarks_differ :
    (diagram.fixedMark .positive).pullback three.map ≠ (diagram.fixedMark .negative).pullback three.map := by
  intro eq
  let readChart := diagram.affineFixedIdentificationEquiv three .positive
  let leg := diagram.chartOverlapRight two three
  have same : rightMatrix .positive = rightMatrix .negative :=
    congrArg (fun f : type_of% ((diagram.fixedMark FixedName.positive).pullback three.map) =>
      Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients leg)
        ((readChart f).matrices ())) eq
  exact namedFixed_geometric_overlap_wrong_mark ((namedFixed_geometric_overlap .positive).1.trans same)

/-- The same original positive fixed name on the same D(3) vertex has a
different actual column when its value is replaced by the other lawful
mark. The existing D(6) readout distinguishes the two pulled marks. -/
theorem markedLocalization_rejects_changed_fixedValue : originalFixedColumn ≠ changedFixedColumn := by
  intro columns
  let sourceFrame := originalFixedFrame (P := markedSpec) (T := integral) .positive ()
  let u := pullFreeFrame chartMap.left sourceFrame
  let H := (diagram.fixedMark .positive).onSort ()
  let K := (diagram.fixedMark .negative).onSort ()
  have same : u.hom ≫ (Scheme.Modules.pullback chartMap.left).map H.hom =
      u.hom ≫ (Scheme.Modules.pullback chartMap.left).map K.hom := by
    have frame : u.hom = pullFreeColumn chartMap.left sourceFrame.hom :=
      (pullFreeColumn_frame_hom chartMap.left sourceFrame).symm
    rw [frame, ← pullFreeColumn_comp, ← pullFreeColumn_comp]
    exact ((markedDiagram.pullbackFixedPin chartMap .positive ()).symm.trans columns).trans
      (changed.pullbackFixedPin chartMap .positive ())
  apply pulledFixedMarks_differ
  apply SheafPolynomialEndpointIso.ext
  funext s
  cases s
  apply Iso.ext
  exact (cancel_epi u.hom).1 same

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
