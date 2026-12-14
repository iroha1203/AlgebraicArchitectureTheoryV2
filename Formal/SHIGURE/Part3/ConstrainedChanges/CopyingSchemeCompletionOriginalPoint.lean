import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionNativeComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionFixtureFamily

/-! # The original admitted Copying record and fixed identification -/

universe r hr a ha i hi w hw j hj k hk
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport PrimitiveDiagramCoefficientContextExamples
open SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section TestedRecord
variable {B : Type r} [Category.{hr} B] {A : Type a} [Category.{ha} A]
  {I : Type i} [Category.{hi} I] (family : CoefficientTheoryFamily.{a,i,ha,hi,hw,w} A I)
  (test : B ⥤ A) (J : Type j) [Category.{hj} J]

/-- Reindex the total semantics of a coefficient family along the given tests to supply the diagram
targets of Theorem 8.12, step 2. -/
private abbrev nativeMeaning := test.toPseudoFunctor.comp (totalCoefficientFamily family)
/-- For the chosen shape and coefficient tests, take primitive diagram records as the target of
restoration in Theorem 8.12, step 3. -/
private abbrev originalRecords := nativeTestedPrimitiveDiagramRecordFamily family test J
/-- Equip the tested primitive records with a singleton parameter for the conditional completion
example following Theorem 8.12. -/
private abbrev originalData := data (originalRecords family test J)

/-- Use the coherent singleton decoration and unrestricted admission to form the record family
before imposing (8.1). -/
private abbrev testedAdmission :=
  admittedFamily (originalData family test J) (coherent (originalRecords family test J))
    (fun _ _ => True) (fun {_ _} _ _ _ => trivial)

/-- Evaluate every admitted primitive record under the chosen tests, dropping the singleton
parameter as in Theorem 8.12, step 3. -/
private abbrev testedReadout :=
  originalTestedAdmittedReadout family test J
    (originalData family test J) (coherent (originalRecords family test J))
    (fun _ _ => True) (fun {_ _} _ _ _ => trivial)

variable (S : B) (X : Core (J ⥤ (nativeMeaning family test).obj (.mk S)))

/-- Admit the canonical restored primitive diagram with its original singleton parameter. -/
private def testedOriginalRecord : (testedAdmission family test J).obj (.mk S) :=
  let raw : (originalRecords family test J).obj (.mk S) :=
    ((nativeTestedPrimitiveDiagramRecordRestoration family test J).app S).obj X
  let marked : NativeDecoratedTransport.Records ((originalData family test J).decoration S) :=
    ⟨⟨raw, Discrete.mk PUnit.unit⟩⟩
  ⟨marked, trivial⟩

/-- Read the very same native diagram by the canonical original reader counit. -/
private def testedOriginalRecordIso :
    ((testedReadout family test J).app S).obj (testedOriginalRecord family test J S X) ≅ X :=
  (primitiveDiagramRecordEquivalence (family.obj (.mk (test.obj S)))).counitIso.app X

variable {X} {Y : Core (J ⥤ (nativeMeaning family test).obj (.mk S))}

/-- Restore the original native comparison and keep its singleton witness. -/
private def testedOriginalRecordMap (f : X ⟶ Y) :
    testedOriginalRecord family test J S X ⟶ testedOriginalRecord family test J S Y :=
  let restoration := (nativeTestedPrimitiveDiagramRecordRestoration family test J).app S
  let comparison : TotalEndpointIso ((originalData family test J).decoration S)
      (testedOriginalRecord family test J S X).obj.of
      (testedOriginalRecord family test J S Y).obj.of :=
    ⟨restoration.mapIso (asIso f), parameterIso _ _⟩
  ObjectProperty.homMk (Core.isoMk comparison.toIso).hom

/-- The actual reader counit recovers the whole original comparison. -/
private theorem testedOriginalRecordMap_readout (f : X ⟶ Y) :
    ((testedReadout family test J).app S).map (testedOriginalRecordMap family test J S f) ≫
        (testedOriginalRecordIso family test J S Y).hom =
      (testedOriginalRecordIso family test J S X).hom ≫ f := by
  let e := primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk (test.obj S)))
  change e.functor.map (e.inverse.map f) ≫ (e.counitIso.app Y).hom =
    (e.counitIso.app X).hom ≫ f
  exact e.counitIso.hom.naturality f

end TestedRecord

section TestedIdentification
variable {B : Type r} [Category.{hr} B] {A : Type a} [Category.{ha} A]
  {I : Type i} [Category.{hi} I] (family : CoefficientTheoryFamily.{a,i,ha,hi,hw,w} A I)
  (test : B ⥤ A) (J : Type j) [Category.{hj} J] (atBase : CompletionCoefficientAnchor B)
  {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (nativeMeaning family test).obj (.mk atBase.base))
  (X : Core (J ⥤ (nativeMeaning family test).obj (.mk atBase.base)))
  (α : ι ⋙ X.of ≅ fixed)

/-- The original fixed identification and coefficient unit supply precisely the outer alpha. -/
private def testedOriginalEndpoint :
    (basedDiagramRecordEndpointFamily atBase (nativeMeaning family test)
      (testedAdmission family test J) (testedReadout family test J) ι fixed).obj
        (.mk atBase.base) :=
  let raw := testedOriginalRecord family test J atBase.base X
  let mark : (diagramRestriction ι).obj
        (((testedReadout family test J).app atBase.base).obj raw) ≅
      ((basedCompletionRealizationPoint atBase
        (diagramGroupoidFamily (nativeMeaning family test) K) (Core.mk fixed)).app atBase.base).obj
          (Discrete.mk PUnit.unit) :=
    (diagramRestriction ι).mapIso (testedOriginalRecordIso family test J atBase.base X) ≪≫
      Core.isoMk α ≪≫
      (basedCompletionRealizationPointAtBase atBase
        (diagramGroupoidFamily (nativeMeaning family test) K) (Core.mk fixed)).symm
  ⟨raw, Discrete.mk PUnit.unit, mark⟩

variable {X α}
variable (D D' : DiagramCompletion ι fixed)

/-- Use the completion's own identification from Definition 8.11 to mark the restored record at the
base of the coefficient family. -/
private abbrev testedCompletionEndpoint :=
  testedOriginalEndpoint family test J atBase ι fixed D.fst (fixedIdentification ι fixed D)

/-- Lift the original Γ, using both its original fixed square and the reader counit. -/
private def testedCompletionComparison (f : D ⟶ D') :
    testedCompletionEndpoint family test J atBase ι fixed D ⟶
      testedCompletionEndpoint family test J atBase ι fixed D' := by
  let read := (testedReadout family test J).app atBase.base
  let restrict := diagramRestriction (A := (nativeMeaning family test).obj (.mk atBase.base)) ι
  let marked := testedOriginalRecordMap family test J atBase.base f.fst
  let leftRead := (testedOriginalRecordIso family test J atBase.base D.fst).hom
  let rightRead := (testedOriginalRecordIso family test J atBase.base D'.fst).hom
  let coeffUnit := (basedCompletionRealizationPointAtBase atBase
    (diagramGroupoidFamily (nativeMeaning family test) K) (Core.mk fixed)).inv
  have readLaw := testedOriginalRecordMap_readout family test J atBase.base f.fst
  have restrictedRead :
      restrict.map (read.map marked) ≫ restrict.map rightRead =
        restrict.map leftRead ≫ restrict.map f.fst := by
    rw [← restrict.map_comp, ← restrict.map_comp]
    exact congrArg restrict.map readLaw
  have oldSquare := endpointFiber_hom_condition restrict (Core.mk fixed) f
  refine ⟨marked, 𝟙 _, ?_⟩
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  change restrict.map (read.map marked) ≫ (restrict.map rightRead ≫ (D'.iso.hom ≫ coeffUnit)) =
    restrict.map leftRead ≫ (D.iso.hom ≫ coeffUnit)
  calc
    restrict.map (read.map marked) ≫ restrict.map rightRead ≫ D'.iso.hom ≫ coeffUnit =
        (restrict.map (read.map marked) ≫ restrict.map rightRead) ≫ D'.iso.hom ≫ coeffUnit :=
      (Category.assoc _ _ _).symm
    _ = (restrict.map leftRead ≫ restrict.map f.fst) ≫ D'.iso.hom ≫ coeffUnit :=
      congrArg (fun g => g ≫ D'.iso.hom ≫ coeffUnit) restrictedRead
    _ = restrict.map leftRead ≫ (restrict.map f.fst ≫ D'.iso.hom) ≫ coeffUnit := by
      simp only [Category.assoc]
    _ = restrict.map leftRead ≫ D.iso.hom ≫ coeffUnit :=
      congrArg (fun g => restrict.map leftRead ≫ g ≫ coeffUnit) oldSquare

end TestedIdentification

/-- For the conditional completions after Theorem 8.12, this example admits every primitive
parallel-pair record with its singleton parameter. -/
abbrev admitted := testedAdmission (choices.copyingContextFamily retained) tests WalkingParallelPair

/-- The evaluation in Theorem 8.12, step 3, reads each admitted record as a diagram in the
retained context, forgetting the singleton parameter. -/
abbrev readout := testedReadout (choices.copyingContextFamily retained) tests WalkingParallelPair

/-- The target categories for the diagrams in Definition 8.11 come from the retained copying
semantics evaluated on the chosen scheme tests. -/
abbrev meaning := nativeMeaning (choices.copyingContextFamily retained) tests

/-- In Definition 8.11 the fixed subcategory here is the whole parallel pair. Each admitted
record carries an identification with the transported diagram. -/
abbrev endpoints :=
  basedDiagramRecordEndpointFamily anchor meaning admitted readout
    (𝟭 WalkingParallelPair) diagram

/-- Read any actual original Copying completion and its complete fixed identification. -/
def basedEndpointOf (D : DiagramCompletion (𝟭 WalkingParallelPair) diagram) :
    endpoints.obj (.mk anchor.base) :=
  testedCompletionEndpoint (choices.copyingContextFamily retained) tests WalkingParallelPair anchor
    (𝟭 WalkingParallelPair) diagram D

/-- The original accepted record uses its own fixed identification. -/
def basedOriginalEndpoint : endpoints.obj (.mk anchor.base) :=
  basedEndpointOf completion

/-- The same primitive H now uses its independently changed fixed identification. -/
def basedFlippedEndpoint : endpoints.obj (.mk anchor.base) :=
  basedEndpointOf flippedCompletion

/-- The genuine Γ lifts to the native based endpoint fiber with its full original fixed equation. -/
def basedOriginalGamma : basedOriginalEndpoint ⟶ basedFlippedEndpoint :=
  testedCompletionComparison (choices.copyingContextFamily retained) tests WalkingParallelPair
    anchor (𝟭 WalkingParallelPair) diagram completion flippedCompletion originalComparison

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
