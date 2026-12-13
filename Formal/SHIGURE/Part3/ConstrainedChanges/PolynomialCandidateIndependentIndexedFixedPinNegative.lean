import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExample

/-!
# A whole original comparison rejects a changed fixed mark of the same name

## Implementation notes

Use the existing nonlinear model with two separately prescribed proper identifications. Replace
only the value of the positive name by the other lawful sign. The identity whole Execution
comparison still exists, but the actual named-pins predicate fails. The existing geometric
D(2)/D(3) negative distinguishes the two original marks after restriction to D(6).
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialSupportedTerminals PolynomialCandidateIndexedExecution PolynomialCandidateNativePins
open PolynomialCandidatePointPairwise.RawPairwiseGL
open ActualModelExamples

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- Assign the negative identification to both names to test preservation of the positive mark alone
in Definition 8.5. -/
private def changed : IndependentMarkedDiagram spec integral :=
  { diagram with fixedMark := fun f => by cases f <;> exact diagram.fixedMark .negative }

/-- Use a discrete singleton translation groupoid to isolate the fixed identification condition in
Definition 8.5. -/
private abbrev Index := Discrete PUnit.{1}
/-- Fix the unique index object for both readings of the signed marks in the Definition 8.5 test. -/
private abbrev star : Index := ⟨PUnit.unit⟩
/-- Give the singleton index the constant diagram specification so translation leaves the fixed
names of Definition 8.5 unchanged. -/
private abbrev index := constantOriginalDiagramIndex spec Index

/-- Use a Boolean label to vary the fixed marks in a test of Definition 8.5 with no named path
relations. -/
private def read (_ : Index) (b : Bool) : {A : IndependentMarkedDiagram spec integral // A.OriginalRelations} :=
  match b with
  | false => ⟨diagram, fun r => nomatch r⟩
  | true => ⟨changed, fun r => nomatch r⟩

/-- Choose the original pair of signed marks as the source for both comparison tests in Definition
8.5. -/
private abbrev D : Σ _ : Index, Bool := ⟨star, false⟩
/-- Choose the altered reading at the same index to test the effect of changing a single mark in
Definition 8.5. -/
private abbrev E : Σ _ : Index, Bool := ⟨star, true⟩
/-- Align the two readings by reflexivity to compare their common underlying execution before
imposing the marks of Definition 8.5. -/
private abbrev diagrams := ofIndependentDiagrams (D := fun _ : Index => spec) (alignment := fun _ => rfl) read
/-- Extract the prescribed names from both readings for the preservation test of Definition 8.5. -/
private abbrev names := independentNamedPins index read

/-- Use the unchanged execution and identity index to exhibit a comparison before the named
equations of Definition 8.5 are imposed. -/
private def sameWhole : Comparison diagrams index.theory D E where
  index := 𝟙 star
  whole := Iso.refl _
  vertex_base v := by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ index.theory.map (𝟙 star) v
    rw [index.theory.map_id]

/-- Pick the positive identification at the sole vertex and fixed sort where the two Definition 8.5
readings differ. -/
private abbrev fixedName : FixedNames spec spec.shape rfl () := ⟨⟨.positive, rfl⟩, ()⟩

/-- Inject the positive fixed name into the rank-one pin family to test the corresponding equation
of Definition 8.5. -/
private def selected : (names.names 1 ()).obj star :=
  Sum.inr (Sum.inr (Sum.inl ⟨fixedName, rfl⟩))

/-- Restrict a proposed equality of signed marks via D(3) to D(6), where the overlap matrices
distinguish the names in Definition 8.5. -/
private theorem sameReading_rejected (eq : diagram.fixedMark .positive = diagram.fixedMark .negative) : False := by
  let readChart := diagram.affineFixedIdentificationEquiv three .positive
  let leg := diagram.chartOverlapRight two three
  have same : rightMatrix .positive = rightMatrix .negative :=
    congrArg (fun f : type_of% (diagram.fixedMark FixedName.positive) =>
      Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients leg)
        ((readChart (f.pullback three.map)).matrices ())) eq
  exact namedFixed_geometric_overlap_wrong_mark ((namedFixed_geometric_overlap .positive).1.trans same)

/-- The same bare whole original Execution comparison fails the actual
named-pins predicate when the positive fixed name receives the other lawful mark. -/
theorem sameWhole_rejects_changed_namedFixedPin : ¬ PreservesNamedPins diagrams index.theory names sameWhole := by
  intro h
  have named := h 1 () selected
  change map (Marked.freeModuleSheaf integral.left 1) (𝟙 _) (names.pin D 1 () selected) =
    names.pin E 1 () ((names.names 1 ()).map (𝟙 star) selected) at named
  rw [PolynomialCandidateNativePins.map_id, (names.names 1 ()).map_id] at named
  let rank := (freeRankIso integral.left (spec.fixedRanks .positive ()).symm).hom
  let frame := (originalFixedFrame (P := spec) (T := integral) .positive ()).hom
  let old := ((diagram.fixedMark .positive).onSort ()).hom
  let new := ((diagram.fixedMark .negative).onSort ()).hom
  change (⟨SortName.parameter, rank ≫ frame ≫ old⟩ :
      Points (Marked.freeModuleSheaf integral.left 1) (diagram.originalVertex ())) =
    ⟨SortName.parameter, rank ≫ frame ≫ new⟩ at named
  have maps : rank ≫ frame ≫ old = rank ≫ frame ≫ new := eq_of_heq (Sigma.mk.inj_iff.mp named).2
  apply sameReading_rejected
  apply SheafPolynomialEndpointIso.ext
  funext s
  cases s
  apply Iso.ext
  exact (cancel_epi frame).1 ((cancel_epi rank).1 maps)

/-- With the same original vertex and name at the identity index, two
distinct assigned sorts fail the actual indexed position condition. -/
theorem sameIndex_rejects_changed_namedSort :
    ¬ PinsRespectIndex index.theory ({
      names := fun _ _ => (Functor.const Index).obj PUnit
      pin := fun x _ v _ => by
        cases v
        cases x.2
        · exact ⟨SortName.parameter, 0⟩
        · exact ⟨SortName.state, 0⟩ } : NamedPins diagrams) := by
  intro h
  have position := h D E (𝟙 star) 1 () PUnit.unit
  rw [index.theory.map_id] at position
  change SortName.parameter = SortName.state at position
  cases position

/-- Use the reflexive comparison of the unchanged reading as a positive test of marked Hom recovery
in Theorem 8.6. -/
private def acceptedWhole : IndependentNativeMarkedHom index read D D :=
  ⟨Comparison.refl (N := diagrams) (T := index.theory) D,
    PreservesNamedPins.refl (N := diagrams) (T := index.theory) (marks := names) D⟩

/-- Specialize Theorem 8.6 to endomorphisms of the original signed diagram to recover its marked
identity. -/
private abbrev originalMarkedHom := independentIndexedNativeHomEquiv index read D D
/-- Use the Hom equivalence of Theorem 8.6 with the altered target to test whether the bare identity
has a marked preimage. -/
private abbrev changedMarkedHom := independentIndexedNativeHomEquiv index read D E
/-- Infer the domain of the altered Hom equivalence to quantify over all possible readouts in the
Theorem 8.6 rejection test. -/
private abbrev coordinateType {A B : Type*} (_ : A ≃ B) := A

/-- Recover the original fixed names' whole identity comparison from the
actual independently prescribed marks before changing the positive name. -/
def originalFixedMarks_indexedReadout := originalMarkedHom.symm acceptedWhole

/-- The indexed marked Hom round trip returns the same actual whole
comparison and preserves both independently supplied fixed names. -/
theorem originalFixedMarks_indexedReadout_roundtrip :
    originalMarkedHom originalFixedMarks_indexedReadout = acceptedWhole :=
  originalMarkedHom.apply_symm_apply acceptedWhole

/-- Using the same original mark by name, no whole marked readout can give
the bare comparison after its target value is replaced by the other sign. -/
theorem changedFixedMark_has_no_indexedReadout :
    ¬ ∃ c : coordinateType changedMarkedHom, (changedMarkedHom c).val = sameWhole := by
  rintro ⟨c, same⟩
  have preserves := (changedMarkedHom c).property
  exact sameWhole_rejects_changed_namedFixedPin (by simpa only [same] using preserves)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
