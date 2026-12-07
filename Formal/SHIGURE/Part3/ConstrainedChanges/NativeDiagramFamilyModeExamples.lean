import Formal.SHIGURE.Part3.ConstrainedChanges.NativeSetDiagramFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveNativeChangeExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictification

/-! # Native fixed-identification and witness examples -/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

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
