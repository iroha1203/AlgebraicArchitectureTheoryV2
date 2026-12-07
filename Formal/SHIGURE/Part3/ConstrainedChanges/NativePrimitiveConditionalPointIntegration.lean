import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalJointTransport

/-! # Original primitive edges and the single conditional coefficient point

The original whole fixed K-diagram and its outer identification supply each
selected vertex point. Original ordinary edges retain their native parameters
and witnesses when consumed by the existing polynomial conditional factory.
-/

universe r j hj k hk a ha b hb c hc w hw q hq e
noncomputable section

namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section OriginalPrimitiveEdgePoint
variable {J : Type j} [Category.{hj} J] {I : Type b} [Category.{hb} I]
  (F : TheorySemantics.{b,hb,w,hw} I)
  (decoration : Pseudofunctor
    (LocallyDiscrete (ChangeGroupoid (TotalCategory F))ᵒᵖ) Cat.{hq,q})
  (extra : Records decoration → Prop)

/-- The native conditional base is extracted from the original primitive
edge itself, never supplied as a second native change between diagrams. -/
def primitiveEdgeChange (c : PrimitiveDiagramRecords (J := J) F)
    {i l : J} (f : i ⟶ l) : ChangeGroupoid (TotalCategory F) :=
  Core.mk (Arrow.mk (c.val.edge f))

/-- The same actual ordinary H and its original parameter witness form
COND1's admitted native record at that edge. -/
def primitiveEdgeAdmittedRecord (c : PrimitiveDiagramRecords (J := J) F)
    {i l : J} (f : i ⟶ l)
    (witness : decoration.obj (.mk (op (primitiveEdgeChange F c f))))
    (good : extra (Core.mk
      (⟨primitiveEdgeChange F c f, witness⟩ : Pseudofunctor.CoGrothendieck decoration))) :
    (show ObjectProperty (Records decoration) from extra).FullSubcategory :=
  ⟨Core.mk (⟨primitiveEdgeChange F c f, witness⟩ :
    Pseudofunctor.CoGrothendieck decoration), good⟩

/-- Forgetting just the extra test and native witness reads exactly the
original primitive H, including its full theory and state component. -/
theorem primitiveEdgeAdmittedRecord_readout
    (c : PrimitiveDiagramRecords (J := J) F) {i l : J} (f : i ⟶ l)
    (witness : decoration.obj (.mk (op (primitiveEdgeChange F c f))))
    (good : extra (Core.mk
      (⟨primitiveEdgeChange F c f, witness⟩ : Pseudofunctor.CoGrothendieck decoration))) :
    ((projection decoration).obj
      (primitiveEdgeAdmittedRecord F decoration extra c f witness good).obj).of.hom =
        c.val.edge f := rfl

variable {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (fixed : K ⥤ TotalCategory F)
  (D : PrimitiveTotalCompletion F ι fixed) (k : K) {l : J} (f : ι.obj k ⟶ l)

/-- The one original K-fixed alpha supplies the conditional source
identification at its original fixed vertex; no second alpha is requested. -/
def primitiveEdgeSourceIdentification :
    (EndpointChoice.source.functor (TotalCategory F)).obj
      (primitiveEdgeChange F
        (primitiveCompletionOriginalRecord F ι fixed D).fst f) ≅
        Core.mk (fixed.obj k) :=
  Core.isoMk ((primitiveCompletionOriginalRecord F ι fixed D).iso.hom.iso.app k)

end OriginalPrimitiveEdgePoint

section OriginalFixedPointVertex
variable {R : Type r} [CommRing R]
  (M : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{hc,c})
  {K : Type k} [Category.{hk} K]
  (fixed : K ⥤ M.obj (.mk (CommAlgCat.of R R)))

/-- D3's fixed-diagram point and Construction8.8's single fixed-vertex
point use the same original coefficient arrow on exactly the same model. -/
theorem coefficientFixedDiagramPoint_vertex (S : CommAlgCat.{r} R) (k : K) :
    (((coefficientRealizationPoint (diagramGroupoidFamily M K) (Core.mk fixed)).app S).obj
      (Discrete.mk PUnit.unit)).of.obj k =
    (((coefficientRealizationPoint (modelComparisonFamily M) (Core.mk (fixed.obj k))).app S).obj
      (Discrete.mk PUnit.unit)).of := rfl

end OriginalFixedPointVertex

section ActualPolynomialOriginalFixedVertex
open SHIGURE.PolynomialRealizations
open NativeDecoratedTransport.PolynomialCoefficientPoints
variable {L : Type a} [Category.{ha} L]
  (D : SetTheory.ChosenInterpretations.{r} L)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (R : Type r) [CommRing R]
  {K : Type k} [Category.{hk} K]
  (fixed : K ⥤ (algebraFamily D V R).obj (.mk (CommAlgCat.of R R)))

/-- Construction8.8's actual polynomial root is supplied with exactly the
original realization at a selected vertex of the arbitrary fixed K-diagram.
The native/fixed families are constructed by the main root and every original
raw witness/evaluation/selector argument remains in its returned telescope. -/
def polynomialOriginalFixedVertexConditionalTransport (k : K) (side : EndpointChoice) :=
  NativeDecoratedTransport.polynomialRAlgebraConditionalStrictTransport
    D inside R (Core.mk (fixed.obj k)) side

/-- The same original fixed-vertex realization is recovered at R by the
existing actual polynomial unit comparison, without a new fixed-family input. -/
def polynomialOriginalFixedVertexPointAtBase (k : K) :=
  fixedPoint_atBase D V R (Core.mk (fixed.obj k))

/-- The fixed-diagram coefficient point and the actual single a_R point
transport the identical original vertex through every original algebra map. -/
theorem polynomialOriginalFixedVertexPoint_component (S : CommAlgCat.{r} R) (k : K) :
    (((coefficientRealizationPoint (diagramGroupoidFamily (algebraFamily D V R) K)
      (Core.mk fixed)).app S).obj (Discrete.mk PUnit.unit)).of.obj k =
    (((fixedPoint D V R (Core.mk (fixed.obj k))).app S).obj
      (Discrete.mk PUnit.unit)).of :=
  coefficientFixedDiagramPoint_vertex (algebraFamily D V R) fixed S k

end ActualPolynomialOriginalFixedVertex

section ActualPolynomialOriginalPrimitiveEdge
open SHIGURE.PolynomialRealizations
open NativeDecoratedTransport.PolynomialCoefficientPoints
variable {L : Type a} [Category.{ha} L]
  (D : SetTheory.ChosenInterpretations.{r} L)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (V : D.ClosedContextFamily) (R : Type r) [CommRing R]
  {J : Type j} [Category.{hj} J] (S : CommAlgCat.{r} R)
  (decoration : Pseudofunctor
    (LocallyDiscrete (ChangeGroupoid ((algebraFamily D V R).obj (.mk S)))ᵒᵖ) Cat.{hq,q})
  (extra : Records decoration → Prop)

/-- The actual polynomial conditional record is constructed from the same
original primitive edge in the actual Spec(S) fiber and its original witness.
No change between whole J-diagrams is substituted for that edge. -/
def polynomialOriginalPrimitiveEdgeAdmittedRecord
    (c : PrimitiveDiagramRecords (J := J)
      ((SheafContextFamilies.chosenCoefficientFamily D V).obj
        (.mk ((algebraSpecTests R).obj S))))
    {i l : J} (f : i ⟶ l) :=
  primitiveEdgeAdmittedRecord
    ((SheafContextFamilies.chosenCoefficientFamily D V).obj
      (.mk ((algebraSpecTests R).obj S))) decoration extra c f

end ActualPolynomialOriginalPrimitiveEdge

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] strictExpandedDiagramRecordsGroupoid

section ActualPolynomialWholeOriginalConditional
open SHIGURE.PolynomialRealizations
open NativeDecoratedTransport.PolynomialCoefficientPoints
variable {L : Type a} [Category.{ha} L]
  (D : SetTheory.ChosenInterpretations.{r} L)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (R : Type r) [CommRing R]
  {J : Type j} [Category.{hj} J] {Kfix : Type k} [Category.{hk} Kfix]
  (ι : Kfix ⥤ J)
  (fixed : Kfix ⥤ (algebraFamily D V R).obj (.mk (CommAlgCat.of R R)))
  (hinj : Function.Injective ι.obj)

/-- Construct the entire original polynomial admitted-diagram conditional
transport from the same canonical Spec tests and actual G3 native comparison.
Every raw record/witness/evaluation/selector argument remains in the returned
telescope. The whole original fixed K-diagram supplies its point internally. -/
def polynomialOriginalDiagramConditionalStrictTransport :=
  nativeTestedOriginalDiagramConditionalStrictTransport
    (SheafContextFamilies.chosenCoefficientFamily D V)
    (SheafContextFamilies.chosenCoefficientFamily D U)
    (algebraSpecTests R) J (polynomialAlgebraContextComparison D inside R)
    ι fixed hinj

/-- The target whole fixed diagram retains exactly the native image of
the same single original a_R at every original fixed vertex. -/
theorem polynomialOriginalDiagramConditional_target_vertex (k : Kfix) :
    Core.mk ((fixed ⋙ (polynomialAlgebraContextComparison D inside R).app
      (CommAlgCat.of R R)).obj k) =
      ((polynomialAlgebraContextComparison D inside R).app (CommAlgCat.of R R)).core.obj
        (Core.mk (fixed.obj k)) := rfl

end ActualPolynomialWholeOriginalConditional

section ActualSetWholeOriginalConditional
variable {I : Type b} [Category.{hb} I]
  (D : SetTheory.ChosenInterpretations.{r} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (R : Type r) [CommRing R]
  {J : Type j} [Category.{hj} J] {Kfix : Type k} [Category.{hk} Kfix]
  (ι : Kfix ⥤ J)
  (fixed : Kfix ⥤ (totalCoefficientFamily
    (D.setContextCoefficientFamily (CommAlgCat.{r} R) V)).obj (.mk (CommAlgCat.of R R)))
  (hinj : Function.Injective ι.obj)

/-- The actual Set contexts construct the native comparison internally
before the same original whole-diagram/witness/evaluation inputs are read.
The tested total family uses the identity test functor and unchanged models. -/
def setOriginalDiagramConditionalStrictTransport :=
  nativeTestedOriginalDiagramConditionalStrictTransport
    (D.setContextCoefficientFamily (CommAlgCat.{r} R) V)
    (D.setContextCoefficientFamily (CommAlgCat.{r} R) U)
    (𝟭 (CommAlgCat.{r} R)) J
    (FamilyComparison.baseReindex (𝟭 (CommAlgCat.{r} R))
      (setContextJointComparison D (CommAlgCat.{r} R) inside))
    ι fixed hinj

end ActualSetWholeOriginalConditional

end SHIGURE.ConstrainedChanges
