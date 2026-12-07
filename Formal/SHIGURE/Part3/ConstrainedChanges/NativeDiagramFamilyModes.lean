import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramRecordPresentationResponse
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientTheoryEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveNativeChangeExamples
import Formal.SHIGURE.Part3.SemanticChanges.CopyingTheorySemantics
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDomainFamily
import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextAdapter

/-! # Actual model rows in the general diagram construction

Set, tensor, copying and specified-domain rows are the completed native rows;
no family equivalence or comparison is input. The same arbitrary-J construction
acts on all their ordinary model arrows. A written-Law integer model supplies
an actual square with an independent cyclic record witness and α-dependent V.

Implementation notes: native row assembly and its already proved unit/composition
modifications are reused. The example's model satisfies the existing nonempty
left-unit Law; changing only α changes its original evaluation. The original
record groupoid retains its nontrivial loop even when the diagram is constant.
-/

universe u j hj b hb t ht v c s hs
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open PrimitiveCoefficientTheoryEvaluation

/-- Actual set models use the original native coefficient family at the selected theory. -/
def nativeSetDiagramMeaning (k : Type u) [CommRing k] (T : Theory.{u}) :=
  coefficientFiber (SHIGURE.SemanticChanges.setCoefficientFamily (CommAlgCat.{u} k)) T

/-- Actual tensor rows retain scalar extension, every linear model map and their original modifications. -/
def nativeTensorDiagramMeaning (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Presentation k) :=
  coefficientFiber ((SHIGURE.SemanticChanges.TensorTheory.tensorRows k).assemble
    SHIGURE.SemanticChanges.TensorTheory.tensorUnitNatural
    SHIGURE.SemanticChanges.TensorTheory.tensorCompNatural) P

/-- Actual copying rows retain arbitrary scheme restriction, every native model map and original interchange. -/
def nativeCopyingDiagramMeaning (T : Theory.{u}) :=
  coefficientFiber (SHIGURE.SemanticChanges.CopyingTheory.copyingRows.assemble
    SHIGURE.SemanticChanges.CopyingTheory.copyingUnitNatural
    SHIGURE.SemanticChanges.CopyingTheory.copyingCompNatural) T

/-- Actual specified-domain tensor rows retain relations, domains and entire partial-value maps. -/
def nativeSpecifiedDiagramMeaning (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k) :=
  coefficientFiber ((SHIGURE.SemanticChanges.TensorTheory.Specified.tensorRows k).assemble
    SHIGURE.SemanticChanges.TensorTheory.Specified.tensorUnitNatural
    SHIGURE.SemanticChanges.TensorTheory.Specified.tensorCompNatural) P

/-- All set-model diagrams and complete comparisons inherit actual coefficient transport. -/
def nativeSetDiagramFamily (k : Type u) [CommRing k] (T : Theory.{u})
    (J : Type j) [Category.{hj} J] := diagramGroupoidFamily (nativeSetDiagramMeaning k T) J

/-- All tensor-model diagrams and complete comparisons inherit actual coefficient transport. -/
def nativeTensorDiagramFamily (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Presentation k) (J : Type j) [Category.{hj} J] :=
  diagramGroupoidFamily (nativeTensorDiagramMeaning k P) J

/-- All copying-model diagrams and comparisons inherit the native scheme transport. -/
def nativeCopyingDiagramFamily (T : Theory.{u}) (J : Type j) [Category.{hj} J] :=
  diagramGroupoidFamily (nativeCopyingDiagramMeaning T) J

/-- All specified-domain diagrams retain their entire native partial-operation data. -/
def nativeSpecifiedDiagramFamily (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k) (J : Type j) [Category.{hj} J] :=
  diagramGroupoidFamily (nativeSpecifiedDiagramMeaning k P) J

/-- The set fiber is the entire native Model category, not an evaluation image. -/
theorem nativeSetDiagramFamily_obj (k : Type u) [CommRing k] (T : Theory.{u})
    (J : Type j) [Category.{hj} J] (S : CommAlgCat.{u} k) :
    (nativeSetDiagramFamily k T J).obj (.mk S) = Cat.of (Core (J ⥤ Model T)) := rfl

/-- The tensor fiber contains all lawful native tensor models and all ordinary linear edges. -/
theorem nativeTensorDiagramFamily_obj (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Presentation k)
    (J : Type j) [Category.{hj} J] (S : CommAlgCat.{u} k) :
    (nativeTensorDiagramFamily k P J).obj (.mk S) =
      Cat.of (Core (J ⥤ SHIGURE.SemanticChanges.TensorTheory.Models P S)) := rfl

/-- The copying fiber contains all native lawful copying models over the actual scheme. -/
theorem nativeCopyingDiagramFamily_obj (T : Theory.{u}) (J : Type j) [Category.{hj} J]
    (S : AlgebraicGeometry.Scheme.{u}ᵒᵖ) :
    (nativeCopyingDiagramFamily T J).obj (.mk S) =
      Cat.of (Core (J ⥤ SHIGURE.SemanticChanges.CopyingTheory.Models T S.unop)) := rfl

/-- The specified-domain fiber is the full native Law subcategory, including all domain-preserving arrows. -/
theorem nativeSpecifiedDiagramFamily_obj (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k)
    (J : Type j) [Category.{hj} J] (S : CommAlgCat.{u} k) :
    (nativeSpecifiedDiagramFamily k P J).obj (.mk S) =
      Cat.of (Core (J ⥤ SHIGURE.SemanticChanges.TensorTheory.Specified.Models P S)) := rfl

/-- Set coefficient transport is the whole identity functor on actual diagrams and every comparison. -/
theorem nativeSetDiagramFamily_transport (k : Type u) [CommRing k] (T : Theory.{u})
    (J : Type j) [Category.{hj} J] {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((nativeSetDiagramFamily k T J).map f.toLoc).toFunctor = 𝟭 (Core (J ⥤ Model T)) := rfl

/-- Tensor coefficient transport is actual native scalar extension on the whole diagram and every comparison. -/
theorem nativeTensorDiagramFamily_transport (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Presentation k)
    (J : Type j) [Category.{hj} J] {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((nativeTensorDiagramFamily k P J).map f.toLoc).toFunctor =
      diagramMeaningTransport J (SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f) := rfl

/-- Copying scheme transport acts by the native copying reduct on all original diagrams and comparisons. -/
theorem nativeCopyingDiagramFamily_transport (T : Theory.{u}) (J : Type j) [Category.{hj} J]
    {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    ((nativeCopyingDiagramFamily T J).map f.toLoc).toFunctor =
      diagramMeaningTransport J (SHIGURE.Copying.restrictCopyingCoefficients T f.unop) := rfl

/-- Specified-domain scalar extension retains the full relation/domain/value transport on every diagram arrow. -/
theorem nativeSpecifiedDiagramFamily_transport (k : Type u) [CommRing k]
    (P : SHIGURE.SemanticChanges.TensorTheory.Specified.Presentation k)
    (J : Type j) [Category.{hj} J] {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((nativeSpecifiedDiagramFamily k P J).map f.toLoc).toFunctor =
      diagramMeaningTransport J (SHIGURE.SemanticChanges.TensorTheory.Specified.coefficientChange P f) := rfl

section OriginalInterchange
variable {B : Type b} [Category.{hb} B] {T : Type t} [Category.{ht} T]
  (F : SHIGURE.SemanticChanges.CoefficientTheoryFamily.{b,t,hb,ht,v,c} B T)
  (J : Type j) [Category.{hj} J]

/-- Lift the original actual coefficient/theory or coefficient/context χ to complete arbitrary-J diagrams. -/
def nativeDiagramInterchange {R S : B} (b : R ⟶ S) {X Y : T} (f : X ⟶ Y) :
    diagramMeaningTransport J (F.theoryPullback R f) ⋙ diagramMeaningTransport J (F.coefficientChange b X) ≅
      diagramMeaningTransport J (F.coefficientChange b Y) ⋙ diagramMeaningTransport J (F.theoryPullback S f) :=
  diagramMeaningTransportIso J (F.interchange b f)

/-- Each actual diagram χ component is exactly the original native χ, retaining the original state at that vertex. -/
theorem nativeDiagramInterchange_component {R S : B} (b : R ⟶ S) {X Y : T} (f : X ⟶ Y)
    (D : Core (J ⥤ F.fiber R Y)) (i : J) :
    (((nativeDiagramInterchange F J b f).hom.app D).iso.hom.app i) =
      (F.interchange b f).hom.app (D.of.obj i) := rfl

/-- The actual coefficient-unit modification commutes with diagram χ at every original vertex. -/
theorem nativeDiagramInterchange_coefficientUnit (R : B) {X Y : T} (f : X ⟶ Y)
    (D : Core (J ⥤ F.fiber R Y)) (i : J) :
    (F.coefficientUnit R X).hom.app ((F.theoryPullback R f).obj (D.of.obj i)) =
      (((nativeDiagramInterchange F J (𝟙 R) f).hom.app D).iso.hom.app i) ≫
        (F.theoryPullback R f).map ((F.coefficientUnit R Y).hom.app (D.of.obj i)) := by
  rw [nativeDiagramInterchange_component]
  exact F.interchange_coefficientUnit R f (D.of.obj i)

/-- The actual coefficient compositor commutes with diagram χ, including the original transported intermediate state. -/
theorem nativeDiagramInterchange_coefficientComposition {R S U : B} (b : R ⟶ S) (c : S ⟶ U)
    {X Y : T} (f : X ⟶ Y) (D : Core (J ⥤ F.fiber R Y)) (i : J) :
    (F.coefficientComposition b c X).hom.app ((F.theoryPullback R f).obj (D.of.obj i)) ≫
        (((nativeDiagramInterchange F J (b ≫ c) f).hom.app D).iso.hom.app i) =
      (F.coefficientChange c X).map ((((nativeDiagramInterchange F J b f).hom.app D).iso.hom.app i)) ≫
        (((nativeDiagramInterchange F J c f).hom.app
          ((diagramMeaningTransport J (F.coefficientChange b Y)).obj D)).iso.hom.app i) ≫
          (F.theoryPullback U f).map ((F.coefficientComposition b c Y).hom.app (D.of.obj i)) := by
  simp only [nativeDiagramInterchange_component]
  exact F.interchange_coefficientComposition b c f (D.of.obj i)

/-- The native theory unit commutes with diagram χ at every original state. -/
theorem nativeDiagramInterchange_theoryUnit {R S : B} (b : R ⟶ S) (X : T)
    (D : Core (J ⥤ F.fiber R X)) (i : J) :
    (F.coefficientChange b X).map ((F.theoryUnit R X).hom.app (D.of.obj i)) ≫
        (((nativeDiagramInterchange F J b (𝟙 X)).hom.app D).iso.hom.app i) =
      (F.theoryUnit S X).hom.app ((F.coefficientChange b X).obj (D.of.obj i)) := by
  rw [nativeDiagramInterchange_component]
  exact F.interchange_theoryUnit b X (D.of.obj i)

/-- Both theory-composition χ components retain the original pullback state on all diagram vertices. -/
theorem nativeDiagramInterchange_theoryComposition {R S : B} (b : R ⟶ S)
    {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) (D : Core (J ⥤ F.fiber R Z)) (i : J) :
    (F.coefficientChange b X).map ((F.theoryComposition R f g).hom.app (D.of.obj i)) ≫
        (((nativeDiagramInterchange F J b (f ≫ g)).hom.app D).iso.hom.app i) =
      (((nativeDiagramInterchange F J b f).hom.app
          ((diagramMeaningTransport J (F.theoryPullback R g)).obj D)).iso.hom.app i) ≫
        (F.theoryPullback S f).map ((((nativeDiagramInterchange F J b g).hom.app D).iso.hom.app i)) ≫
          (F.theoryComposition S f g).hom.app ((F.coefficientChange b Z).obj (D.of.obj i)) := by
  simp only [nativeDiagramInterchange_component]
  exact F.interchange_theoryComposition b f g (D.of.obj i)

end OriginalInterchange

/-- Read the whole diagram cell of an original strong transformation before specializing any native model category. -/
private theorem nativeDiagramStrongInterchange {B : Type b} [Category.{hb} B]
    {M N : Pseudofunctor (LocallyDiscrete B) Cat.{v,c}}
    (J : Type j) [Category.{hj} J] (η : Pseudofunctor.StrongTrans M N)
    {a z : B} (f : a ⟶ z) :
    (diagramFamilyComparison J (FamilyComparison.ofStrong η)).naturality f =
      diagramMeaningTransportIso J (Cat.Hom.toNatIso (η.naturality f.toLoc)) := rfl

namespace NativeTensorDiagramContext
open SHIGURE.SemanticChanges.TensorTheory
variable {k : Type u} [CommRing k] {I : Type s} [Category.{hs} I]
  {D : ChosenInterpretations k I} (A : ChosenIdentifications D)
  {U V : ChosenContextFamily A} (inside : U ≤ V) (R : CommAlgCat.{u} k)
  (J : Type j) [Category.{hj} J]

/-- Original chosen tensor contexts induce a full diagram-family comparison on all native linear models and arrows. -/
def comparison := diagramFamilyComparison J (FamilyComparison.ofStrong (chosenContextChange A inside R))

/-- The complete diagram context/theory χ is induced by the same original native tensor cell, on all models, vertices and comparisons. -/
theorem interchange {i l : I} (f : i ⟶ l) :
    (comparison A inside R J).naturality f.op =
      diagramMeaningTransportIso J (chosenContextInterchange A inside R f) :=
  nativeDiagramStrongInterchange J (chosenContextChange A inside R) f.op

/-- The actual coefficient/context comparison is generated at the original retained context-inclusion arrow, including scalar modifications. -/
def coefficientInterchange {S : CommAlgCat.{u} k} (b : R ⟶ S) (i : I) :=
  nativeDiagramInterchange ((tensorRows k).assemble tensorUnitNatural tensorCompNatural) J b
    (Context.between (inside i)).arrow

end NativeTensorDiagramContext


namespace NativeSpecifiedDiagramContext
open SHIGURE.SemanticChanges.TensorTheory.Specified
variable {k : Type u} [CommRing k] {I : Type s} [Category.{hs} I]
  (D : ChosenContextInterpretations k I) {U V : D.ContextFamily} (inside : U ≤ V)
  (R : CommAlgCat.{u} k) (J : Type j) [Category.{hj} J]

/-- Native specified-domain context restriction acts on all original diagrams and entire partial-value arrows. -/
def comparison := diagramFamilyComparison J (FamilyComparison.ofStrong (chosenContextChange D inside R))

/-- The whole specified-domain diagram χ is induced by the actual native context cell, retaining every model, vertex and comparison. -/
theorem interchange {i l : I} (f : i ⟶ l) :
    (comparison D inside R J).naturality f.op =
      diagramMeaningTransportIso J (chosenContextInterchange D inside R f) :=
  nativeDiagramStrongInterchange J (chosenContextChange D inside R) f.op

/-- Original specified-domain context inclusions consume the same global native scalar/context χ and modifications. -/
def coefficientInterchange {S : CommAlgCat.{u} k} (b : R ⟶ S) (i : I) :=
  nativeDiagramInterchange ((tensorRows k).assemble tensorUnitNatural tensorCompNatural) J b
    (Context.between (inside i)).arrow

end NativeSpecifiedDiagramContext

attribute [local instance] strictExpandedDiagramRecordsGroupoid
namespace NativeDiagramWitnessExample
open EvaluatedDiagramStrictificationExamples

/-- This actual integer model satisfies the existing written left-unit Law on nullary zero and binary addition. -/
def model : Model NativeExamples.theory :=
  ⟨NativeExamples.integers 0, (NativeExamples.lawful_iff 0).2 rfl⟩

/-- Every integer multiple defines an actual native model homomorphism of the Lawful model. -/
def scale (n : Int) : model ⟶ model := ObjectProperty.homMk
  { onSort := fun _ (a : Int) => n * a
    total_comm := by
      intro op xs
      cases op with
      | false => change n * (0 : Int) = 0; exact mul_zero n
      | true =>
        change Int.mul n (Int.add (xs .here) (xs (.there .here))) =
          Int.add (Int.mul n (xs .here)) (Int.mul n (xs (.there .here)))
        exact mul_add n _ _
    relation_mem := fun r => nomatch r
    partial_mem := fun p => nomatch p
    partial_comm := fun p => nomatch p
    quantity_comm := fun q => nomatch q }

/-- The actual integer negation preserves the written Law and is its own native inverse. -/
def negate : model ≅ model where
  hom := scale (-1)
  inv := scale (-1)
  hom_inv_id := by
    apply Model.hom_ext
    intro s a
    change Int.mul (-1) (Int.mul (-1) a) = a
    simp
  inv_hom_id := by
    apply Model.hom_ext
    intro s a
    change Int.mul (-1) (Int.mul (-1) a) = a
    simp

/-- The actual model square fixes both original edges as native identities. -/
def square : squareShape ⥤ Model NativeExamples.theory := (Functor.const _).obj model

/-- Its fixed span remains the same original diagram in both α fixtures. -/
def fixed : WalkingSpan ⥤ Model NativeExamples.theory := inclusion ⋙ square

/-- Independent cyclic records retain every original witness while selecting the same actual model square. -/
def records : WitnessRecords ⥤ Core (squareShape ⥤ Model NativeExamples.theory) :=
  (Functor.const _).obj (Core.mk square)

/-- The native negation is used only in the specified fixed identification. -/
def negativeMark : fixed ≅ fixed := NatIso.ofComponents (fun _ => negate) (by
  intro i l f
  change (𝟙 _) ≫ negate.hom = negate.hom ≫ (𝟙 _)
  rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id])

/-- The same original record and actual square with identity α supplies the positive strict display. -/
def positive : ExpandedDiagramRecords inclusion fixed records :=
  ⟨SingleObj.star _, diagramCompletionObj inclusion fixed square (Iso.refl _), Iso.refl _⟩

/-- Change only α, retaining the identical original record, square and whole θ. -/
def negative : ExpandedDiagramRecords inclusion fixed records :=
  ⟨SingleObj.star _, diagramCompletionObj inclusion fixed square negativeMark, Iso.refl _⟩

/-- The positive actual model display satisfies the existing D1 strict predicate. -/
theorem positive_strict : IsStrictExpandedDiagram inclusion fixed records positive := ⟨rfl, rfl⟩

/-- The actual native nonidentity fixed mark fails the same strict predicate on the identical model square. -/
theorem negative_not_strict : ¬ IsStrictExpandedDiagram inclusion fixed records negative := by
  rintro ⟨h, same⟩
  cases h
  have atOne := congrArg (fun z : inclusion ⋙ square ≅ fixed =>
    (z.hom.app WalkingSpan.zero).hom.onSort () (1 : Int)) same
  change (-1 : Int) * 1 = 1 at atOne
  exact (by decide : (-1 : Int) * 1 ≠ 1) atOne

/-- The original parameter n is tested through the complete original fixed α, rather than through the underlying diagram alone. -/
def evaluation (n : Int) : OriginalDiagramRecordFiber inclusion fixed records ⥤ Discrete Int where
  obj x := ⟨(x.iso.hom.iso.hom.app WalkingSpan.zero).hom.onSort () n⟩
  map {x y} f := eqToHom (congrArg Discrete.mk (by
    have square := endpointFiber_hom_condition (records ⋙ diagramRestriction inclusion) (Core.mk fixed) f
    have value := congrArg (fun g : (records ⋙ diagramRestriction inclusion).obj x.fst ⟶ Core.mk fixed =>
      (g.iso.hom.app WalkingSpan.zero).hom.onSort () n) square
    change (y.iso.hom.iso.hom.app WalkingSpan.zero).hom.onSort () n =
      (x.iso.hom.iso.hom.app WalkingSpan.zero).hom.onSort () n at value
    exact value.symm))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The original parameter is unchanged under the positive fixed identification. -/
theorem positive_value (n : Int) :
    ((expandedDiagramEvaluation inclusion fixed records (evaluation n)).obj positive).as = n := rfl

/-- The identical parameter changes sign when only the fixed α is changed. -/
theorem negative_value (n : Int) :
    ((expandedDiagramEvaluation inclusion fixed records (evaluation n)).obj negative).as = -n := by
  change (-1 : Int) * n = -n
  exact neg_one_mul n

/-- The original evaluation condition V={n} accepts the positive strict actual model and keeps its witness. -/
def positiveAllowed (n : Int) :
    EvaluatedFiber ((IsStrictExpandedDiagram inclusion fixed records).ι ⋙
      expandedDiagramEvaluation inclusion fixed records (evaluation n)) ({n} : Set Int) :=
  ⟨⟨positive, positive_strict⟩, ⟨⟨n, rfl⟩⟩, Iso.refl _⟩

/-- For the same n=1, changing only α rejects the actual original H/V fixture. -/
theorem negative_not_allowed :
    ¬ ∃ x : EvaluatedFiber (expandedDiagramEvaluation inclusion fixed records (evaluation 1)) ({1} : Set Int),
      x.fst = negative := by
  rintro ⟨x, same⟩
  have value := Discrete.eq_of_hom x.iso.hom
  rw [same] at value
  have marked : x.snd.as.val = (1 : Int) := x.snd.as.property
  have impossible : (-1 : Int) = 1 := (negative_value 1).symm.trans (value.trans marked)
  exact (by decide : (-1 : Int) ≠ 1) impossible

/-- The same positive actual completion occurs in the genuine set-coefficient completion family over every integer algebra. -/
def coefficientCompletion (S : CommAlgCat.{0} Int) :
    (coefficientDiagramCompletionFamily (nativeSetDiagramMeaning Int NativeExamples.theory) inclusion fixed).obj (.mk S) :=
  positive.snd

/-- The independent record has a genuine nontrivial cyclic witness loop. -/
def witnessLoop : positive ⟶ positive :=
  ⟨Multiplicative.ofAdd (1 : ZMod 2), 𝟙 _, by simp [records]⟩

/-- The original witness remains nonidentity before any display change. -/
theorem witnessLoop_nonidentity : witnessLoop ≠ 𝟙 positive := by
  intro same
  have value := congrArg (fun f : positive ⟶ positive => Multiplicative.toAdd f.fst) same
  change (1 : ZMod 2) = 0 at value
  exact one_ne_zero value

/-- The actual D1 strictification retains the entire same nontrivial original witness. -/
theorem strict_witness_record :
    ((strictifyExpandedDiagramRecords inclusion fixed records inclusion_injective).map witnessLoop).hom.fst =
      Multiplicative.ofAdd (1 : ZMod 2) :=
  strictifyExpandedDiagramRecords_record inclusion fixed records inclusion_injective witnessLoop

end NativeDiagramWitnessExample
end SHIGURE.ConstrainedChanges
