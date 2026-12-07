import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramJointSelectorPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalJointTransportCore

/-! # Original admissible primitive diagrams in the strict record display

The primitive diagram family is generated from D2's original vertices, every
ordinary edge and the original identity/composition Laws. COND1 adds only its
original parameter witnesses and independent extra predicate over those same
records. Its generated readout composes with D3's actual primitive evaluation;
there is no additional native change between diagrams as an input.
-/

universe r hr j hj k hk a ha b hb c hc w hw q hq e
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] strictExpandedDiagramRecordsGroupoid

section NonconstantOriginalFamily
variable {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A B)
  (J : Type j) [Category.{hj} J]

/-- Generate the coefficient family of original primitive diagrams using
D2's complete component reader at each actual native coefficient fiber. -/
def nativePrimitiveDiagramRecordFamily :=
  equivalentFiberFamily (diagramGroupoidFamily (totalCoefficientFamily family) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk S))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk S)))

/-- The same original primitive records evaluate to the actual native whole
J-diagram family; both fiber equivalences are generated, never input fields. -/
def nativePrimitiveDiagramRecordEvaluation :
    FamilyComparison (nativePrimitiveDiagramRecordFamily family J)
      (diagramGroupoidFamily (totalCoefficientFamily family) J) :=
  equivalentFiberEvaluation (diagramGroupoidFamily (totalCoefficientFamily family) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk S))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk S)))

end NonconstantOriginalFamily

section OriginalSetRecords
variable {R : Type r} [CommRing R]
  {J : Type j} [Category.{hj} J]
  (P : ParameterData.{_,_,q,hq} (primitiveSetDiagramRecordFamily (J := J) R))
  (coherent : ParameterCoherence P)
  (extra : ∀ S, Records (P.decoration S) → Prop)
  (keep : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extra S x →
    extra T ((recordMap ((primitiveSetDiagramRecordFamily (J := J) R).map f.toLoc).toFunctor
      (P.decoration S) (P.decoration T) (P.map f)).obj x))

/-- The admitted family uses the original native witness groupoid and the
same independent extra condition; no witness or comparison is quotiented. -/
local instance nativeAdmittedDiagramGroupoid (S : CommAlgCat.{r} R) :
    Groupoid ((admittedFamily P coherent extra (@keep)).obj (.mk S)) :=
  inferInstanceAs (Groupoid
    ((show ObjectProperty (Records (P.decoration S)) from extra S).FullSubcategory))

/-- COND1's original admitted readout feeds D3's generated primitive diagram
reader, preserving the entire original ordinary diagram rather than an endpoint. -/
def nativeSetAdmittedDiagramReadout :
    FamilyComparison (admittedFamily P coherent extra (@keep))
      (diagramGroupoidFamily (PrimitiveOutputRules.setModelFamily (CommAlgCat.{r} R)) J) :=
  (admittedReadout P coherent extra (@keep)).comp (primitiveSetDiagramRecordEvaluation R)

/-- An independently supplied original primitive record and its exact native
parameter witness construct the admitted record without any diagram replacement. -/
def nativeSetAdmittedPrimitiveRecord (S : CommAlgCat.{r} R)
    (c : PrimitiveDiagramRecords (J := J) setTheorySemantics)
    (witness : (P.decoration S).obj (.mk (op c)))
    (good : extra S (Core.mk (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S)))) :
    (admittedFamily P coherent extra (@keep)).obj (.mk S) :=
  ⟨Core.mk (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S)), good⟩

/-- The base retains the complete original raw vertices, H and relation data. -/
theorem nativeSetAdmittedPrimitiveRecord_original (S : CommAlgCat.{r} R)
    (c : PrimitiveDiagramRecords (J := J) setTheorySemantics)
    (witness : (P.decoration S).obj (.mk (op c)))
    (good : extra S (Core.mk (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S)))) :
    (nativeSetAdmittedPrimitiveRecord P coherent extra (@keep) S c witness good).obj.of.base = c := rfl

/-- The actual output edge is the original primitive edge, including its
possibly noninvertible state map and original quotient-theory component. -/
theorem nativeSetAdmittedPrimitiveRecord_edge (S : CommAlgCat.{r} R)
    (c : PrimitiveDiagramRecords (J := J) setTheorySemantics)
    (witness : (P.decoration S).obj (.mk (op c)))
    (good : extra S (Core.mk (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S))))
    {i l : J} (f : i ⟶ l) :
    (((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app S).obj
      (nativeSetAdmittedPrimitiveRecord P coherent extra (@keep) S c witness good)).of.map f =
        c.val.edge f := rfl

/-- The original native witness is stored literally, rather than replaced
by a proof of admissibility or a chosen representative. -/
theorem nativeSetAdmittedPrimitiveRecord_witness (S : CommAlgCat.{r} R)
    (c : PrimitiveDiagramRecords (J := J) setTheorySemantics)
    (witness : (P.decoration S).obj (.mk (op c)))
    (good : extra S (Core.mk (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S)))) :
    (nativeSetAdmittedPrimitiveRecord P coherent extra (@keep) S c witness good).obj.of.fiber = witness := rfl

variable {K : Type k} [Category.{hk} K] (ι : K ⥤ J) (fixed : K ⥤ TotalModel)

/-- Keep the one original outer fixed identification from D2's complete
packet while attaching only the original admissibility witness to its record. -/
def nativeSetAdmittedOriginalCompletion (S : CommAlgCat.{r} R)
    (D : PrimitiveTotalCompletion setTheorySemantics ι fixed)
    (witness : (P.decoration S).obj (.mk (op (primitiveCompletionOriginalRecord
      setTheorySemantics ι fixed D).fst)))
    (good : extra S (Core.mk
      (⟨(primitiveCompletionOriginalRecord setTheorySemantics ι fixed D).fst, witness⟩ :
        Pseudofunctor.CoGrothendieck (P.decoration S)))) :
    OriginalDiagramRecordFiber ι fixed ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app S) :=
  ⟨nativeSetAdmittedPrimitiveRecord P coherent extra (@keep) S
      (primitiveCompletionOriginalRecord setTheorySemantics ι fixed D).fst witness good,
    (primitiveCompletionOriginalRecord setTheorySemantics ι fixed D).snd,
    (primitiveCompletionOriginalRecord setTheorySemantics ι fixed D).iso⟩

/-- The entire original fixed theory/state alpha remains the unique outer
fixed identification; no second alpha is added to the primitive record. -/
theorem nativeSetAdmittedOriginalCompletion_identification (S : CommAlgCat.{r} R)
    (D : PrimitiveTotalCompletion setTheorySemantics ι fixed)
    (witness : (P.decoration S).obj (.mk (op (primitiveCompletionOriginalRecord
      setTheorySemantics ι fixed D).fst)))
    (good : extra S (Core.mk
      (⟨(primitiveCompletionOriginalRecord setTheorySemantics ι fixed D).fst, witness⟩ :
        Pseudofunctor.CoGrothendieck (P.decoration S)))) :
    (nativeSetAdmittedOriginalCompletion P coherent extra (@keep) ι fixed S D witness good).iso =
      (primitiveCompletionOriginalRecord setTheorySemantics ι fixed D).iso := rfl

end OriginalSetRecords
namespace NativeConditionalDiagramGate
open PrimitiveDiagramRecordGate SetTotalIsoExamples TotalComparisonSquareBasicExamples
attribute [local instance] nativeAdmittedDiagramGroupoid

variable {R : Type r} [CommRing R]
  (P : ParameterData.{_,_,q,hq}
    (primitiveSetDiagramRecordFamily (J := WalkingParallelPair) R))
  (coherent : ParameterCoherence P)
  (extra : ∀ S, Records (P.decoration S) → Prop)
  (keep : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extra S x →
    extra T ((recordMap ((primitiveSetDiagramRecordFamily (J := WalkingParallelPair) R).map f.toLoc).toFunctor
      (P.decoration S) (P.decoration T) (P.map f)).obj x))
  (witness : (P.decoration (CommAlgCat.of R R)).obj (.mk (op original.fst)))
  (good : extra (CommAlgCat.of R R) (Core.mk
    (⟨original.fst, witness⟩ : Pseudofunctor.CoGrothendieck
      (P.decoration (CommAlgCat.of R R)))))

/-- The actual source13 noninvertible primitive packet and its nonidentity
fixed alpha receive the same original native parameter witness. -/
def admittedOriginal :=
  nativeSetAdmittedOriginalCompletion P coherent extra (@keep)
    (𝟭 WalkingParallelPair) fixed (CommAlgCat.of R R) packet witness good

/-- The original record is displayed over its actual completion, rather
than replaced by an independently supplied strict native image. -/
def admittedDisplay :
    ExpandedDiagramRecords (𝟭 WalkingParallelPair) fixed
      ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app (CommAlgCat.of R R)) :=
  (restoreOriginalDiagramRecords (𝟭 WalkingParallelPair) fixed
    ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app (CommAlgCat.of R R))).obj
      (admittedOriginal P coherent extra (@keep) witness good)

/-- D1's actual replacement strictifies only the displayed completion and
keeps the original noninvertible raw H and its independent parameter record. -/
def admittedStrictDisplay :
    StrictExpandedDiagramRecords (𝟭 WalkingParallelPair) fixed
      ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app (CommAlgCat.of R R)) :=
  (strictifyExpandedDiagramRecords (𝟭 WalkingParallelPair) fixed
    ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app (CommAlgCat.of R R))
    Function.injective_id).obj (admittedDisplay P coherent extra (@keep) witness good)

/-- The exact noninvertible state from D2 survives the actual strict display. -/
theorem strict_original_edge :
    (admittedStrictDisplay P coherent extra (@keep) witness good).obj.fst.obj.of.base.val.state
      WalkingParallelPairHom.left = changeFalse.fiber := rfl

variable {E : Type e}
  (evaluation : OriginalDiagramRecordFiber (𝟭 WalkingParallelPair) fixed
    ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app (CommAlgCat.of R R)) ⥤ Discrete E)
  (V : Set E)

/-- The original alpha-dependent evaluation is applied to this same admitted
primitive packet; D3 constructs both strictification stages internally. -/
def evaluatedEquivalence :=
  originalEvaluatedDiagramStrictificationEquivalence (𝟭 WalkingParallelPair) fixed
    ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app (CommAlgCat.of R R))
    Function.injective_id evaluation V

/-- The complete original selector witness defines an independent solution
of the same supplied evaluation at the same fixed alpha. -/
def allowedOriginal (value : V)
    (computed : (evaluation.obj (admittedOriginal P coherent extra (@keep) witness good)).as = value.val) :
    EvaluatedFiber evaluation V :=
  ⟨admittedOriginal P coherent extra (@keep) witness good,
    Discrete.mk value, eqToIso (Discrete.ext computed)⟩

/-- Restore the strict hatted solution using the generated inverse, with
no extra strict-equivalence or image-completion assumption. -/
def allowedStrict (value : V)
    (computed : (evaluation.obj (admittedOriginal P coherent extra (@keep) witness good)).as = value.val) :=
  (evaluatedEquivalence P coherent extra (@keep) evaluation V).inverse.obj
    (allowedOriginal P coherent extra (@keep) witness good evaluation V value computed)

/-- Both evaluated strictification stages preserve the entire original H,
parameter witness and extra-admissibility record literally. -/
theorem allowedStrict_record (value : V)
    (computed : (evaluation.obj (admittedOriginal P coherent extra (@keep) witness good)).as = value.val) :
    (allowedStrict P coherent extra (@keep) witness good evaluation V value computed).fst.obj.fst =
      (admittedOriginal P coherent extra (@keep) witness good).fst := rfl

/-- The same generated equivalence classifies all original gamma, including
nontrivial witness loops; neither fullness nor a finished classifier is input. -/
def allComparisons :=
  originalEvaluatedDiagramComparisonEquiv (𝟭 WalkingParallelPair) fixed
    ((nativeSetAdmittedDiagramReadout P coherent extra (@keep)).app (CommAlgCat.of R R))
    Function.injective_id evaluation V

end NativeConditionalDiagramGate


section NativeAdmittedPrimitiveFamilies
attribute [local instance] NativeDecoratedTransport.originalJointAdmittedGroupoid
variable {R : Type r} [CommRing R] {I : Type b} [Category.{hb} I]
  (family : CoefficientTheoryFamily.{r+1,b,r,hb,hw,w} (CommAlgCat.{r} R) I)
  {J : Type j} [Category.{hj} J]
  (P : ParameterData.{_,_,q,hq} (nativePrimitiveDiagramRecordFamily family J))
  (coherent : ParameterCoherence P)
  (extra : ∀ S, Records (P.decoration S) → Prop)
  (keep : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extra S x →
    extra T ((recordMap ((nativePrimitiveDiagramRecordFamily family J).map f.toLoc).toFunctor
      (P.decoration S) (P.decoration T) (P.map f)).obj x))

/-- The same canonical admitted full-subcategory groupoid is available in
this independent coefficient-family section, with no additional data field. -/
local instance nativeAdmittedPrimitiveDiagramGroupoid (S : CommAlgCat.{r} R) :
    Groupoid ((admittedFamily P coherent extra (@keep)).obj (.mk S)) :=
  inferInstanceAs (Groupoid
    ((show ObjectProperty (Records (P.decoration S)) from extra S).FullSubcategory))

/-- Supply the quantified groupoid property required by D3's existing
coefficient strictification, using those same canonical fiber instances. -/
local instance nativeAdmittedPrimitiveDiagramIsGroupoid :
    ∀ S : CommAlgCat.{r} R,
      IsGroupoid ((admittedFamily P coherent extra (@keep)).obj (.mk S)) :=
  fun _S => inferInstance

/-- The original admitted witnesses project through the same generated
primitive reader, including every actual native ordinary edge and comparison. -/
def nativeAdmittedPrimitiveDiagramReadout :
    FamilyComparison (admittedFamily P coherent extra (@keep))
      (diagramGroupoidFamily (totalCoefficientFamily family) J) :=
  (admittedReadout P coherent extra (@keep)).comp
    (nativePrimitiveDiagramRecordEvaluation family J)

/-- Attach the original witness and extra test to the original D2 primitive
record in the actual coefficient fiber; no new native change is supplied. -/
def nativeAdmittedPrimitiveRecord (S : CommAlgCat.{r} R)
    (c : PrimitiveDiagramRecords (J := J) (family.obj (.mk S)))
    (witness : (P.decoration S).obj (.mk (op c)))
    (good : extra S (Core.mk
      (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S)))) :
    (admittedFamily P coherent extra (@keep)).obj (.mk S) :=
  ⟨Core.mk (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S)), good⟩

/-- The actual generated readout retains the original noninvertible edge,
its quotient-theory translation and the original native state map. -/
theorem nativeAdmittedPrimitiveRecord_edge (S : CommAlgCat.{r} R)
    (c : PrimitiveDiagramRecords (J := J) (family.obj (.mk S)))
    (witness : (P.decoration S).obj (.mk (op c)))
    (good : extra S (Core.mk
      (⟨c, witness⟩ : Pseudofunctor.CoGrothendieck (P.decoration S))))
    {i l : J} (f : i ⟶ l) :
    (((nativeAdmittedPrimitiveDiagramReadout family P coherent extra (@keep)).app S).obj
      (nativeAdmittedPrimitiveRecord family P coherent extra (@keep) S c witness good)).of.map f =
        c.val.edge f := rfl

variable {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (fixed : K ⥤ TotalCategory (family.obj (.mk (CommAlgCat.of R R))))
  (E : CommAlgCat.{r} R ⥤ Type e) (V : Subfunctor E)
  (evaluation : FamilyComparison
    (coefficientDiagramRecordEndpointFamily (totalCoefficientFamily family)
      (admittedFamily P coherent extra (@keep))
      (nativeAdmittedPrimitiveDiagramReadout family P coherent extra (@keep)) ι fixed)
    (discreteValueFamily E))
  (hinj : Function.Injective ι.obj)

/-- The actual D3 coefficient family strictifies the same independently
admitted primitive records, their outer alpha and original evaluation witness. -/
def nativeAdmittedDiagramStrictCoefficientFamily :=
  componentwiseStrictDiagramCoefficientFamily (totalCoefficientFamily family)
    (admittedFamily P coherent extra (@keep))
    (nativeAdmittedPrimitiveDiagramReadout family P coherent extra (@keep))
    ι fixed E V evaluation hinj

/-- Read and restore the same original record between both constructed
strict transports; all coefficient unit/tower cells are the generated ones. -/
def nativeAdmittedDiagramStrictReadComparison :=
  componentwiseStrictDiagramReadComparison (totalCoefficientFamily family)
    (admittedFamily P coherent extra (@keep))
    (nativeAdmittedPrimitiveDiagramReadout family P coherent extra (@keep))
    ι fixed E V evaluation hinj

universe ew
variable (W : CommAlgCat.{r} R ⥤ Type ew)
  (select : ∀ S, W.obj S → E.obj S)
  (selectNatural : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x,
    select T (W.map f x) = E.map f (select S x))

/-- Generate the coefficient transport of the same original admitted diagram
and its arbitrary selector witness. The actual D3 two-stage presentation and
original alpha-dependent evaluation construct every fiber equivalence here. -/
def nativeAdmittedDiagramGeneralSelectorEvaluation :=
  let M := totalCoefficientFamily family
  let A := admittedFamily P coherent extra (@keep)
  let Φ := nativeAdmittedPrimitiveDiagramReadout family P coherent extra (@keep)
  let endpoint := coefficientDiagramRecordEndpointFamily M A Φ ι fixed
  let selection := NativeDecoratedTransport.nativeDiscreteJointMap select (@selectNatural)
  let ordinary := twoPullbackFamily endpoint (discreteValueFamily W)
    (discreteValueFamily E) evaluation selection
  let strict S := Cat.of (CategoricalPullback
    ((IsStrictExpandedDiagram ι
      (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S)).ι ⋙
        expandedDiagramEvaluation ι
          (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)
          (Φ.app S) (evaluation.app S))
    (selection.app S))
  let present S : (strict S : Type _) ≌ (ordinary.obj (.mk S) : Type _) :=
    NativeDecoratedTransport.nativeJointEvaluatedPresentation
      ((expandedDiagramStrictificationEquivalence ι
        (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)
        (Φ.app S) hinj).trans
      (expandedDiagramRecordEquivalence ι
        (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S)))
      (evaluation.app S) (selection.app S)
  equivalentFiberEvaluation ordinary strict present

end NativeAdmittedPrimitiveFamilies

section OriginalGeneralDiagramSelector
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ Core (J ⥤ A))
  (hinj : Function.Injective ι.obj)
  {E : Type e} {W : Type w} [Category W]
  (evaluation : OriginalDiagramRecordFiber ι fixed records ⥤ Discrete E)
  (selector : W ⥤ Discrete E)

/-- D3's two generated strictification stages preserve the original arbitrary
selector rather than replacing its nonunique witnesses by a subset predicate. -/
def nativeOriginalDiagramSelectorEquivalence :
    CategoricalPullback
      ((IsStrictExpandedDiagram ι fixed records).ι ⋙
        expandedDiagramEvaluation ι fixed records evaluation) selector ≌
      CategoricalPullback evaluation selector :=
  NativeDecoratedTransport.nativeJointEvaluatedPresentation
    ((expandedDiagramStrictificationEquivalence ι fixed records hinj).trans
      (expandedDiagramRecordEquivalence ι fixed records)) evaluation selector

end OriginalGeneralDiagramSelector

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section OriginalPrimitiveContextFactory
variable {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (totalCoefficientFamily familyV)
    (totalCoefficientFamily familyU))

/-- Evaluate the original primitive diagram, apply the same native context
at every vertex and ordinary edge, then restore D2's original components.
The record equivalences and every coefficient/context cell are constructed. -/
def nativePrimitiveDiagramRecordContext :
    FamilyComparison (nativePrimitiveDiagramRecordFamily familyV J)
      (nativePrimitiveDiagramRecordFamily familyU J) :=
  ((nativePrimitiveDiagramRecordEvaluation familyV J).comp
    (diagramFamilyComparison J native)).comp
      (equivalentFiberRestoration
        (diagramGroupoidFamily (totalCoefficientFamily familyU) J)
        (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (familyU.obj (.mk S))))
        (fun S => primitiveDiagramRecordEquivalence (J := J) (familyU.obj (.mk S))))

/-- Generate the original admitted comparison from raw decorations on these
same whole primitive diagrams, rather than accepting a completed admitted
comparison or substituting a change between diagrams for an original edge. -/
def nativeOriginalAdmittedPrimitiveDiagramContext :=
  originalAdmittedJointComparison
    (nativePrimitiveDiagramRecordContext familyV familyU J native)

end OriginalPrimitiveContextFactory

section ActualSetPrimitiveContextFactory
variable {I : Type b} [Category.{hb} I]
  (D : SetTheory.ChosenInterpretations.{r} I)
  (B : Type a) [Category.{ha} B]
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (J : Type j) [Category.{hj} J]

/-- The original Set contexts internally supply the native comparison used
by the raw primitive/admitted diagram factory, including its whole chi.
The returned telescope contains only the original decorated witness data. -/
def nativeSetOriginalAdmittedPrimitiveDiagramContext :=
  nativeOriginalAdmittedPrimitiveDiagramContext
    (D.setContextCoefficientFamily B V) (D.setContextCoefficientFamily B U) J
    (setContextJointComparison D B inside)

end ActualSetPrimitiveContextFactory

end SHIGURE.ConstrainedChanges
