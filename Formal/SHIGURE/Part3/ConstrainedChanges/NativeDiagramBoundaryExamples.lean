import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingDiagramContextComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletion
import Formal.SHIGURE.Part3.SemanticChanges.CopyingAuxiliaryPartialContextExamples
import Formal.SHIGURE.Part2.Quotient.CharacteristicTwoPointNonflat

/-! # Native diagram tests at noninvertible, nonflat and proper-context boundaries

The same written-Law integer model has actual zero apex arrows. Independent
cyclic records and the original integer parameter remain in the hatted display.
Its evaluation reads the specified fixed mark and the actual auxiliary partial
value at that same parameter. Changing only the mark gives the negative test.

Implementation notes: cocone completion, evaluated strictification and native
copying restriction are the completed main constructions. Nonflatness and the
required context leaf are consumed from their existing concrete examples.
No completed equivalence, preservation certificate or invertibility of H is input.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDiagramBoundaryExamples
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open EvaluatedDiagramStrictificationExamples
open SHIGURE.SemanticChanges.SetTheory
open SHIGURE.DeclarationContext
attribute [local instance] strictExpandedDiagramRecordsGroupoid

/-- The actual zero map of the Lawful integer model collapses distinct states. -/
theorem zero_not_injective :
    ¬ Function.Injective ((NativeDiagramWitnessExample.scale 0).hom.onSort ()) := by
  intro injective
  have same : (1 : Int) = 0 := injective (show
    (NativeDiagramWitnessExample.scale 0).hom.onSort () (1 : Int) =
      (NativeDiagramWitnessExample.scale 0).hom.onSort () (0 : Int) by rfl)
  exact (by decide : (1 : Int) ≠ 0) same

/-- Thus the original H is genuinely noninvertible in the entire native model category. -/
theorem zero_not_isIso : ¬ IsIso (NativeDiagramWitnessExample.scale 0) := by
  intro isomorphism
  let e := NativeExamples.theory.modelProperty.ι.mapIso
    (asIso (NativeDiagramWitnessExample.scale 0))
  exact zero_not_injective (Structure.isoComponent e ()).injective

/-- Both legs of the fixed original span land at the same actual zero homomorphism. -/
def zeroCocone : Cocone NativeDiagramWitnessExample.fixed where
  pt := NativeDiagramWitnessExample.model
  ι := { app := fun _ => NativeDiagramWitnessExample.scale 0
         naturality := by
           intro i l f
           change (𝟙 _) ≫ NativeDiagramWitnessExample.scale 0 =
             NativeDiagramWitnessExample.scale 0 ≫ (𝟙 _)
           rw [Category.id_comp, Category.comp_id] }

/-- A genuine square is generated from that original cocone, with no completion as input. -/
def square := coconeCompletionDiagram NativeDiagramWitnessExample.fixed zeroCocone

/-- Its apex edge is exactly the native noninvertible H, rather than a display isomorphism. -/
theorem apex_edge : square.map
    (WithTerminal.starTerminal.from (inclusion.obj WalkingSpan.zero)) =
      NativeDiagramWitnessExample.scale 0 := rfl

/-- The original cocone determines the whole fixed completion, including its identification. -/
def completion := coconeCompletion NativeDiagramWitnessExample.fixed zeroCocone

/-- Independent cyclic original records select the same square without discarding witness loops. -/
def records : WitnessRecords ⥤ Core (squareShape ⥤ Model NativeExamples.theory) :=
  (Functor.const _).obj (Core.mk square)

/-- The positive hatted record keeps the actual noninvertible square and original fixed mark. -/
def positive : ExpandedDiagramRecords inclusion NativeDiagramWitnessExample.fixed records :=
  ⟨SingleObj.star _, completion, Iso.refl _⟩

/-- Only α changes; the square, zero H, original record and θ are identical. -/
def negative : ExpandedDiagramRecords inclusion NativeDiagramWitnessExample.fixed records :=
  ⟨SingleObj.star _, diagramCompletionObj inclusion NativeDiagramWitnessExample.fixed square
    (fixedIdentification inclusion NativeDiagramWitnessExample.fixed completion ≪≫
      NativeDiagramWitnessExample.negativeMark), Iso.refl _⟩

/-- Original α is evaluated at the unchanged integer parameter n. -/
def markEvaluation (n : Int) :
    OriginalDiagramRecordFiber inclusion NativeDiagramWitnessExample.fixed records ⥤ Discrete Int where
  obj x := ⟨(x.iso.hom.iso.hom.app WalkingSpan.zero).hom.onSort () n⟩
  map {x y} f := eqToHom (congrArg Discrete.mk (by
    have condition := endpointFiber_hom_condition
      (records ⋙ diagramRestriction inclusion) (Core.mk NativeDiagramWitnessExample.fixed) f
    have value := congrArg (fun g :
        (records ⋙ diagramRestriction inclusion).obj x.fst ⟶ Core.mk NativeDiagramWitnessExample.fixed =>
      (g.iso.hom.app WalkingSpan.zero).hom.onSort () n) condition
    change (y.iso.hom.iso.hom.app WalkingSpan.zero).hom.onSort () n =
      (x.iso.hom.iso.hom.app WalkingSpan.zero).hom.onSort () n at value
    exact value.symm))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The actual proper-context partial operation is tested at that identical original parameter. -/
def partialValue (n : Int) : Int :=
  AuxiliaryPartialExamples.pulledIntegerModel.obj.partialValue AuxiliaryPartialExamples.selectedPartial
    ⟨AuxiliaryPartialExamples.integerInput n, AuxiliaryPartialExamples.integerInput_in_domain n⟩

/-- The value is derived from the original retained domain proofs and auxiliary program. -/
theorem partialValue_eq (n : Int) : partialValue n = n + 1 :=
  AuxiliaryPartialExamples.pulled_partialValue n

/-- A single original evaluation retains both α dependence and the actual same-parameter partial value. -/
def evaluation (n : Int) :=
  markEvaluation n ⋙ Discrete.functor (fun x : Int => (⟨(x, partialValue n)⟩ : Discrete (Int × Int)))

/-- The genuine noninvertible square satisfies the expected H/V value with its original mark. -/
theorem positive_value (n : Int) :
    ((expandedDiagramEvaluation inclusion NativeDiagramWitnessExample.fixed records (evaluation n)).obj positive).as =
      (n, n + 1) := by
  change (n, partialValue n) = (n, n + 1)
  rw [partialValue_eq]

/-- Changing only α changes the first coordinate while keeping the same partial evaluation and parameter. -/
theorem negative_value (n : Int) :
    ((expandedDiagramEvaluation inclusion NativeDiagramWitnessExample.fixed records (evaluation n)).obj negative).as =
      (-n, n + 1) := by
  change ((-1 : Int) * n, partialValue n) = (-n, n + 1)
  rw [neg_one_mul, partialValue_eq]

/-- The positive H/V object contains its actual subset membership witness. -/
def positiveAllowed (n : Int) : EvaluatedFiber
    (expandedDiagramEvaluation inclusion NativeDiagramWitnessExample.fixed records (evaluation n))
    ({(n, n + 1)} : Set (Int × Int)) :=
  ⟨positive, ⟨⟨(n, n + 1), rfl⟩⟩, eqToIso (congrArg Discrete.mk (positive_value n))⟩

/-- The same original condition rejects the α-only negative display at n=1. -/
theorem negative_not_allowed : ¬ ∃ x : EvaluatedFiber
    (expandedDiagramEvaluation inclusion NativeDiagramWitnessExample.fixed records (evaluation 1))
    ({(1, 2)} : Set (Int × Int)), x.fst = negative := by
  rintro ⟨x, same⟩
  have value := Discrete.eq_of_hom x.iso.hom
  rw [same] at value
  have marked : x.snd.as.val = ((1, 2) : Int × Int) := x.snd.as.property
  have impossible := congrArg Prod.fst ((negative_value 1).symm.trans (value.trans marked))
  exact (by decide : (-1 : Int) ≠ 1) impossible

/-- Existing evaluated strictification constructs a strict display from this actual original H/V object. -/
def strictAllowed (n : Int) :=
  (evaluatedExpandedDiagramStrictificationEquivalence inclusion NativeDiagramWitnessExample.fixed records
    inclusion_injective (evaluation n) ({(n, n + 1)} : Set (Int × Int))).inverse.obj (positiveAllowed n)

/-- A nontrivial original cyclic witness is still an actual comparison of the noninvertible square. -/
def witnessLoop : positive ⟶ positive :=
  ⟨Multiplicative.ofAdd (1 : ZMod 2), 𝟙 _, by simp [records]⟩

/-- The original witness does not become the identity merely because its diagram component is identity. -/
theorem witnessLoop_nonidentity : witnessLoop ≠ 𝟙 positive := by
  intro same
  have value := congrArg (fun f : positive ⟶ positive => Multiplicative.toAdd f.fst) same
  change (1 : ZMod 2) = 0 at value
  exact one_ne_zero value

/-- The strict display retains the entire original cyclic witness. -/
theorem strict_witness_record :
    ((strictifyExpandedDiagramRecords inclusion NativeDiagramWitnessExample.fixed records inclusion_injective).map
      witnessLoop).hom.fst = Multiplicative.ofAdd (1 : ZMod 2) :=
  strictifyExpandedDiagramRecords_record inclusion NativeDiagramWitnessExample.fixed records inclusion_injective witnessLoop

/-- An actual copying diagram is built from the written-Law integer model of the proper selected target context. -/
def copyingSquare := (Functor.const squareShape).obj AuxiliaryPartialExamples.nativeCopyingIntegerModel

/-- Apply the actual characteristic-two coefficient restriction to that full copying diagram. -/
def nonflatCopyingSquare := copyingSquare ⋙
  SHIGURE.Copying.restrictCopyingCoefficients
    (Selected.theory (AuxiliaryPartialExamples.targetContext true)) StackGeometry.characteristicTwoPoint

/-- This actual coefficient map is nonflat; the native diagram construction requires no flatness premise. -/
theorem coefficient_not_flat : ¬ Flat StackGeometry.characteristicTwoPoint :=
  StackGeometry.characteristicTwoPoint_not_flat

/-- Both original declaration contexts are proper, with all required leaves still present. -/
theorem contexts_proper :
    Declaration.sort true ∉ AuxiliaryPartialExamples.sourceContext.declarations ∧
      Declaration.total true ∉ (AuxiliaryPartialExamples.targetContext true).declarations :=
  AuxiliaryPartialExamples.contexts_proper

/-- Removing only the required backward domain leaf rejects the same original representative. -/
theorem missing_leaf_rejected : ¬ RepresentativeSupported AuxiliaryPartialExamples.representative
    AuxiliaryPartialExamples.sourceContext (AuxiliaryPartialExamples.targetContext false) :=
  AuxiliaryPartialExamples.unsupported_without_backward

/-- Proper context restriction and nonflat coefficients commute on the actual full copying diagram and all its arrows. -/
theorem copying_context_nonflat :
    copyingSquare ⋙ (AuxiliaryPartialExamples.nativeCopyingPullback (Spec (CommRingCat.of Int)) ⋙
      SHIGURE.Copying.restrictCopyingCoefficients (Selected.theory AuxiliaryPartialExamples.sourceContext)
        StackGeometry.characteristicTwoPoint) =
    copyingSquare ⋙ (SHIGURE.Copying.restrictCopyingCoefficients
      (Selected.theory (AuxiliaryPartialExamples.targetContext true)) StackGeometry.characteristicTwoPoint ⋙
      AuxiliaryPartialExamples.nativeCopyingPullback (Spec (CommRingCat.of (ZMod 2)))) :=
  congrArg (fun F => copyingSquare ⋙ F)
    (AuxiliaryPartialExamples.nativeCopying_coefficient StackGeometry.characteristicTwoPoint)

end SHIGURE.ConstrainedChanges.NativeDiagramBoundaryExamples
