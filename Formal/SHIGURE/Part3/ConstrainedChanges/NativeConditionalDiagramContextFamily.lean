import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalJointTransport

/-! # Original admissible primitive diagrams in the strict record display

The primitive diagram family is generated from D2's original vertices, every
ordinary edge and the original identity/composition Laws. COND1 adds only its
original parameter witnesses and independent extra predicate over those same
records. Its generated readout composes with D3's actual primitive evaluation;
there is no additional native change between diagrams as an input.
-/

universe r j hj k hk a ha b hb c hc w hw q hq e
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

namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section CanonicalTestedPrimitiveRecords
variable {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  {B : Type c} [Category.{hc} B]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]

/-- Construct the original primitive records over the exact tested total
family tests.comp(totalCoefficientFamily family). Each fiber equivalence is
D2's existing original reader at tests.obj S, never an external input. -/
def nativeTestedPrimitiveDiagramRecordFamily :=
  equivalentFiberFamily
    (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk (tests.obj S)))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk (tests.obj S))))

/-- Read the same original H and every comparison into the canonical tested
semantic family, retaining its original coefficient unit and composition. -/
def nativeTestedPrimitiveDiagramRecordEvaluation :
    FamilyComparison (nativeTestedPrimitiveDiagramRecordFamily family tests J)
      (diagramGroupoidFamily
        (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J) :=
  equivalentFiberEvaluation
    (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk (tests.obj S)))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk (tests.obj S))))

/-- Restore the exact original primitive components through the same D2
reader, with no independently supplied completion or comparison family. -/
def nativeTestedPrimitiveDiagramRecordRestoration :
    FamilyComparison
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
      (nativeTestedPrimitiveDiagramRecordFamily family tests J) :=
  equivalentFiberRestoration
    (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk (tests.obj S)))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk (tests.obj S))))

end CanonicalTestedPrimitiveRecords

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] strictExpandedDiagramRecordsGroupoid

section TestedOriginalContext
variable {R : Type r} [CommRing R]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : CommAlgCat.{r} R ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))

/-- The same canonical native comparison acts on the original primitive
records by evaluating, applying it to every original vertex/edge, and restoring. -/
def originalTestedPrimitiveContext :
    FamilyComparison (nativeTestedPrimitiveDiagramRecordFamily familyV tests J)
      (nativeTestedPrimitiveDiagramRecordFamily familyU tests J) :=
  ((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).comp
    (diagramFamilyComparison J native)).comp
      (nativeTestedPrimitiveDiagramRecordRestoration familyU tests J)

/-- The actual original reader counit gives the whole canonical diagram
readout square for the same native transport. -/
def originalTestedPrimitiveContextSquare (S : CommAlgCat.{r} R) :
    (originalTestedPrimitiveContext familyV familyU tests J native).app S ⋙
        (nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J).app S ≅
      (nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).app S ⋙
        (diagramFamilyComparison J native).app S :=
  Functor.isoWhiskerLeft
    ((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).app S ⋙
      (diagramFamilyComparison J native).app S)
    (primitiveDiagramRecordEquivalence (J := J)
      (familyU.obj (.mk (tests.obj S)))).counitIso ≪≫
    Functor.rightUnitor _

/-- Coefficient naturality of that same square follows from the original
reader counit naturality, before any concrete model family is substituted. -/
theorem originalTestedPrimitiveContextSquare_naturality
    {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : (nativeTestedPrimitiveDiagramRecordFamily familyV tests J).obj (.mk S)) :
    (((originalTestedPrimitiveContext familyV familyU tests J native).comp
      (nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J)).naturality f).hom.app x ≫
        ((diagramGroupoidFamily
          (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).map f.toLoc).toFunctor.map
          ((originalTestedPrimitiveContextSquare familyV familyU tests J native S).hom.app x) =
      (originalTestedPrimitiveContextSquare familyV familyU tests J native T).hom.app
        (((nativeTestedPrimitiveDiagramRecordFamily familyV tests J).map f.toLoc).toFunctor.obj x) ≫
        (((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).comp
          (diagramFamilyComparison J native)).naturality f).hom.app x := by
  have original := originalDiagramCell_whiskerLeft
    ((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).comp
      (diagramFamilyComparison J native))
    ((nativeTestedPrimitiveDiagramRecordRestoration familyU tests J).comp
      (nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J))
    (FamilyComparison.identity
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J))
    (fun S => (primitiveDiagramRecordEquivalence (J := J)
      (familyU.obj (.mk (tests.obj S)))).counitIso)
    (fun {_ _} f x => originalDiagramReaderCounit_naturality
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J)
      (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (familyU.obj (.mk (tests.obj S)))))
      (fun S => primitiveDiagramRecordEquivalence (J := J) (familyU.obj (.mk (tests.obj S)))) f x)
    f x
  simpa only [originalTestedPrimitiveContext, originalTestedPrimitiveContextSquare,
    nativeTestedPrimitiveDiagramRecordEvaluation, nativeTestedPrimitiveDiagramRecordRestoration,
    FamilyComparison.comp, FamilyComparison.identity, Iso.trans_hom, Iso.app_hom,
    NatTrans.comp_app, Functor.mapIso_hom, NatIso.ofComponents_hom_app,
    Iso.refl_hom, NatTrans.id_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.id_map, Functor.map_comp,
    @CategoryTheory.Functor.map_id
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk S))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk S)))
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T)))
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).map f.toLoc).toFunctor,
    @CategoryTheory.Category.id_comp
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))),
    @CategoryTheory.Category.comp_id
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))),
    Category.assoc] using original

end TestedOriginalContext

section AbstractTriangle
variable {B : Type b} [Category.{hb} B]
  {M N : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (H : FamilyComparison M N)

/-- The native composition law with its original coefficient triangle,
proved with arrows and model categories still abstract. -/
private theorem originalPointTriangle {a b d : B} (f : a ⟶ b) (g : b ⟶ d)
    (h : a ⟶ d) (same : f ≫ g = h) (x : M.obj (.mk a)) :
    (H.app d).map ((Cat.Hom.toNatIso
      (M.mapComp' f.toLoc g.toLoc h.toLoc
        (congrArg (fun k : a ⟶ d => k.toLoc) same))).hom.app x) ≫
      (H.naturality g).hom.app ((M.map f.toLoc).toFunctor.obj x) ≫
      (N.map g.toLoc).toFunctor.map ((H.naturality f).hom.app x) =
    (H.naturality h).hom.app x ≫
      (Cat.Hom.toNatIso (N.mapComp' f.toLoc g.toLoc h.toLoc
        (congrArg (fun k : a ⟶ d => k.toLoc) same))).hom.app ((H.app a).obj x) := by
  subst h
  change (H.app d).map ((Cat.Hom.toNatIso
      (M.mapComp' f.toLoc g.toLoc (f.toLoc ≫ g.toLoc) rfl)).hom.app x) ≫
      (H.naturality g).hom.app ((M.map f.toLoc).toFunctor.obj x) ≫
      (N.map g.toLoc).toFunctor.map ((H.naturality f).hom.app x) =
    (H.naturality (f ≫ g)).hom.app x ≫
      (Cat.Hom.toNatIso (N.mapComp' f.toLoc g.toLoc (f.toLoc ≫ g.toLoc) rfl)).hom.app
        ((H.app a).obj x)
  rw [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp,
    CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp]
  exact (H.composition f g x).symm

end AbstractTriangle

section ActualCoefficientPoint
variable {R : Type r} [CommRing R]
  {M N : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{hc,c}}
  (H : FamilyComparison M N) (a : M.obj (.mk (CommAlgCat.of R R)))

/-- The one original fixed realization is transported by the original
native cell, rather than an externally supplied finished point comparison. -/
def originalFixedPointNativeSquare (S : CommAlgCat.{r} R) :
    (coefficientRealizationPoint M a).app S ⋙ H.app S ≅
      (coefficientRealizationPoint N ((H.app (CommAlgCat.of R R)).obj a)).app S :=
  NatIso.ofComponents (fun _ => (H.naturality (coefficientStructureMap S)).app a) (by
    intro X Y f
    change (H.app S).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [(H.app S).map_id, Category.id_comp, Category.comp_id])

/-- This fixed-point square retains the same original native coefficient
composition; no completed modification equation is a material input. -/
theorem originalFixedPointNativeSquare_naturality
    {S T : CommAlgCat.{r} R} (f : S ⟶ T) :
    (H.app T).map
        (((coefficientRealizationPoint M a).naturality f).hom.app (Discrete.mk PUnit.unit)) ≫
      (H.naturality f).hom.app
        (((coefficientRealizationPoint M a).app S).obj (Discrete.mk PUnit.unit)) ≫
      (N.map f.toLoc).toFunctor.map ((originalFixedPointNativeSquare H a S).hom.app
        (Discrete.mk PUnit.unit)) =
    (originalFixedPointNativeSquare H a T).hom.app (Discrete.mk PUnit.unit) ≫
      ((coefficientRealizationPoint N
        ((H.app (CommAlgCat.of R R)).obj a)).naturality f).hom.app
        (Discrete.mk PUnit.unit) := by
  simpa only [coefficientRealizationPoint, coefficientRealizationComparison,
    originalFixedPointNativeSquare, NatIso.ofComponents_hom_app, Functor.const,
    Functor.comp_obj] using
    originalPointTriangle H (coefficientStructureMap S) f (coefficientStructureMap T)
      (coefficientStructureMap_comp f) a

end ActualCoefficientPoint

section TestedAdmittedReadout
attribute [local instance] NativeDecoratedTransport.originalJointAdmittedGroupoid
variable {R : Type r} [CommRing R]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : CommAlgCat.{r} R ⥤ A) (J : Type j) [Category.{hj} J]
  (P : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily family tests J))
  (coherent : ParameterCoherence P)
  (extra : ∀ S, Records (P.decoration S) → Prop)
  (keep : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extra S x →
    extra T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily family tests J).map f.toLoc).toFunctor
      (P.decoration S) (P.decoration T) (P.map f)).obj x))

/-- The original admitted witnesses evaluate through D2's same reader into
the exact canonical tested semantic diagram family. -/
def originalTestedAdmittedReadout :
    FamilyComparison (admittedFamily P coherent extra (@keep))
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J) :=
  (admittedReadout P coherent extra (@keep)).comp
    (nativeTestedPrimitiveDiagramRecordEvaluation family tests J)
end TestedAdmittedReadout

section TestedOriginalAdmittedSquares
variable {R : Type r} [CommRing R]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : CommAlgCat.{r} R ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))
  (DV : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily familyV tests J))
  (DU : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily familyU tests J))
  (parameters : ∀ S, DV.decoration S ⟶
    ((originalTestedPrimitiveContext familyV familyU tests J native).app S).op.toPseudoFunctor.comp
      (DU.decoration S))
  (witness : OriginalContextWitness
    (originalTestedPrimitiveContext familyV familyU tests J native) DV DU parameters)
  (fiberNatural : OriginalContextFiberNatural
    (originalTestedPrimitiveContext familyV familyU tests J native) DV DU parameters (@witness))
  (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (extraV : ∀ S, Records (DV.decoration S) → Prop)
  (extraU : ∀ S, Records (DU.decoration S) → Prop)
  (keepV : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extraV S x →
    extraV T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyV tests J).map f.toLoc).toFunctor
      (DV.decoration S) (DV.decoration T) (DV.map f)).obj x))
  (keepU : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extraU S x →
    extraU T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyU tests J).map f.toLoc).toFunctor
      (DU.decoration S) (DU.decoration T) (DU.map f)).obj x))
  (keepContext : ∀ S x, extraV S x → extraU S
    ((recordMap ((originalTestedPrimitiveContext familyV familyU tests J native).app S)
      (DV.decoration S) (DU.decoration S) (parameters S)).obj x))
  (joint : FamilyComparison (admittedFamily DV coherentV extraV (@keepV))
    (admittedFamily DU coherentU extraU (@keepU)))
  (appLaw : ∀ S, joint.app S = admittedMap
    ((originalTestedPrimitiveContext familyV familyU tests J native).app S)
    (DV.decoration S) (DU.decoration S) (parameters S) (extraV S) (extraU S) (keepContext S))
  (gammaLaw : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)),
    HEq ((ObjectProperty.ι (show ObjectProperty (Records (DU.decoration T)) from extraU T)).map
      ((joint.naturality f).hom.app x))
    ((originalContextSquare (originalTestedPrimitiveContext familyV familyU tests J native)
      DV DU parameters (@witness) (@fiberNatural) f).inv.app x.obj))
  (readoutLaw : ∀ S, joint.app S ⋙ (admittedReadout DU coherentU extraU (@keepU)).app S =
    (admittedReadout DV coherentV extraV (@keepV)).app S ⋙
      (originalTestedPrimitiveContext familyV familyU tests J native).app S)

/-- Paste only the original admitted readout, original D2 reader counit and
original shape/meaning comparison into the same fixed-diagram square. -/
def originalTestedAdmittedEndpointSquare
    {Kfix : Type k} [Category.{hk} Kfix] (ι : Kfix ⥤ J) (S : CommAlgCat.{r} R) :
    ((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).comp
      (diagramRestrictionFamilyComparison
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J ι)).app S ⋙
      (diagramFamilyComparison Kfix native).app S ≅
    joint.app S ⋙
      ((originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).comp
        (diagramRestrictionFamilyComparison
          (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J ι)).app S :=
  (Functor.isoWhiskerLeft
    ((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).app S)
    (diagramFamilyShapeMeaningIso J ι native S)).symm ≪≫
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft ((admittedReadout DV coherentV extraV (@keepV)).app S)
      (originalTestedPrimitiveContextSquare familyV familyU tests J native S).symm ≪≫
      Functor.isoWhiskerRight (eqToIso ((readoutLaw S).symm))
        ((nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J).app S))
    (diagramRestriction ι)

include parameters witness fiberNatural keepContext appLaw gammaLaw in
/-- The square's coefficient naturality uses the same generated whole
six-face equation, reader counit and original shape modification. -/
theorem originalTestedAdmittedEndpointSquare_naturality
    {Kfix : Type k} [Category.{hk} Kfix] (ι : Kfix ⥤ J)
    {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) :
    ((((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).comp
      (diagramRestrictionFamilyComparison
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J ι)).comp
      (diagramFamilyComparison Kfix native)).naturality f).hom.app x ≫
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) Kfix).map
        f.toLoc).toFunctor.map
      ((originalTestedAdmittedEndpointSquare familyV familyU tests J native DV DU
        coherentV coherentU extraV extraU (@keepV) (@keepU) joint readoutLaw ι S).hom.app x) =
    (originalTestedAdmittedEndpointSquare familyV familyU tests J native DV DU
      coherentV coherentU extraV extraU (@keepV) (@keepU) joint readoutLaw ι T).hom.app
      (((admittedFamily DV coherentV extraV (@keepV)).map f.toLoc).toFunctor.obj x) ≫
    ((joint.comp ((originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).comp
      (diagramRestrictionFamilyComparison
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J ι))).naturality f).hom.app x := by
  let rv := admittedReadout DV coherentV extraV (@keepV)
  let ru := admittedReadout DU coherentU extraU (@keepU)
  let ev := nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J
  let eu := nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J
  let h := originalTestedPrimitiveContext familyV familyU tests J native
  let nj := diagramFamilyComparison J native
  let nk := diagramFamilyComparison Kfix native
  let pv := originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)
  let pu := originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)
  let sv := diagramRestrictionFamilyComparison
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J ι
  let su := diagramRestrictionFamilyComparison
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J ι
  let raw S := eqToIso ((readoutLaw S).symm)
  have hnraw := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_naturalityOfSixFace joint rv ru h raw
    (fun {_ _} f x => originalRawRecordSixFace h DV DU parameters (@witness) (@fiberNatural)
      coherentV coherentU extraV extraU (@keepV) (@keepU) keepContext joint
      appLaw (@gammaLaw) readoutLaw f x) f x
  let reader S := originalTestedPrimitiveContextSquare familyV familyU tests J native S
  have hnreader := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (nativeTestedPrimitiveDiagramRecordFamily familyV tests J).obj (.mk S)) =>
    originalDiagramCell_inverse (h.comp eu) (ev.comp nj) reader
    (fun {_ _} f x => originalTestedPrimitiveContextSquare_naturality
      familyV familyU tests J native f x) f x
  let first S := Functor.isoWhiskerLeft (rv.app S) (reader S).symm
  let second S := Functor.isoWhiskerRight (raw S) (eu.app S)
  have hnfirst := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerLeft rv (ev.comp nj) (h.comp eu)
    (fun S => (reader S).symm) hnreader f x
  have hnsecond := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerRight (rv.comp h) (joint.comp ru) eu raw hnraw f x
  have hnpaste := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_vertical (pv.comp nj) ((rv.comp h).comp eu) (joint.comp pu)
    first second
    (by
      intro S T f x
      simpa only [pv, first, originalTestedAdmittedReadout, FamilyComparison.comp,
        Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, NatIso.ofComponents_hom_app,
        Functor.comp_obj, Functor.map_comp, Category.assoc] using hnfirst f x)
    (by
      intro S T f x
      simpa only [pu, second, originalTestedAdmittedReadout, FamilyComparison.comp,
        Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, NatIso.ofComponents_hom_app,
        Functor.comp_obj, Functor.map_comp, Category.assoc] using hnsecond f x) f x
  have hnrestrict := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerRight (pv.comp nj) (joint.comp pu) su
    (fun S => first S ≪≫ second S) hnpaste f x
  let shape S := diagramFamilyShapeMeaningIso J ι native S
  have hnshape := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J).obj (.mk S)) =>
    originalDiagramCell_inverse (nj.comp su) (sv.comp nk) shape
    (fun {_ _} f x => (diagramShapeMeaning_modification ι native f x).symm) f x
  have hnshapeRead := fun {S T : CommAlgCat.{r} R} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerLeft pv (sv.comp nk) (nj.comp su)
    (fun S => (shape S).symm) hnshape f x
  have complete := originalDiagramCell_vertical ((pv.comp sv).comp nk) ((pv.comp nj).comp su)
    (joint.comp (pu.comp su))
    (fun S => (Functor.isoWhiskerLeft (pv.app S) (shape S)).symm)
    (fun S => Functor.isoWhiskerRight (first S ≪≫ second S) (su.app S))
    (by
      intro S T f x
      simpa only [FamilyComparison.comp, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
        Functor.mapIso_hom, NatIso.ofComponents_hom_app, Functor.map_comp,
        Category.assoc] using hnshapeRead f x)
    (by
      intro S T f x
      simpa only [FamilyComparison.comp, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
        Functor.mapIso_hom, NatIso.ofComponents_hom_app, Functor.map_comp,
        Category.assoc] using hnrestrict f x)
    f x
  simpa only [pv, pu, sv, su, nk, shape, first, second, raw, reader, rv, eu,
    originalTestedAdmittedEndpointSquare] using complete

end TestedOriginalAdmittedSquares

end SHIGURE.ConstrainedChanges
