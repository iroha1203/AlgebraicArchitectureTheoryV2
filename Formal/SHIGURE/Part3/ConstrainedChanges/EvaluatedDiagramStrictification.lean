import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletion
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! # Original records and evaluation in strict general-diagram completions

The final paragraph of §8.3 retains the original record and every witness
while replacing the displayed actual completion by D1's strict completion.
The record has its own independent diagram functor. Evaluation is defined on
its fixed-identification fiber, so the hatted evaluation reads θ restricted
to the fixed shape followed by the displayed α.

Implementation notes: the hatted presentation is mathlib's actual two-fiber
product with the underlying-diagram functor of DiagramCompletion. Strict
replacement postcomposes the original θ with diagramStrictificationIso;
Functor.copyObj transports every comparison by the resulting actual iso.
The only injectivity hypothesis is the object-injective inclusion used by
D1. No closure of the record groupoid under strict replacement is assumed.
-/

universe j hj k hk a ha c hc e
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ Core (J ⥤ A))

/-- The displayed actual completion forgets just its fixed identification, retaining every ordinary diagram edge. -/
def diagramCompletionUnderlying : DiagramCompletion ι fixed ⥤ Core (J ⥤ A) :=
  CategoricalPullback.π₁ _ _

/-- Hatted objects retain the original record, displayed actual D with α, and whole diagram identification θ. -/
abbrev ExpandedDiagramRecords := CategoricalPullback records (diagramCompletionUnderlying ι fixed)

/-- The original record fiber retains its independently specified fixed identification before evaluation. -/
abbrev OriginalDiagramRecordFiber := EndpointFiber (records ⋙ diagramRestriction ι) (Core.mk fixed)

/-- Transport the original comparison equation through restriction before attaching the displayed α. -/
private theorem restricted_record_square {B : Type*} [Category* B] {M : Type*} [Category* M]
    (R : B ⥤ M) {x x' y y' : B} {z : M}
    (f : x ⟶ x') (g : y ⟶ y') (θ : x ⟶ y) (θ' : x' ⟶ y')
    (α : R.obj y ⟶ z) (α' : R.obj y' ⟶ z)
    (square : f ≫ θ' = θ ≫ g) (fixedSquare : R.map g ≫ α' = α) :
    R.map f ≫ (R.map θ' ≫ α') = R.map θ ≫ α := by
  rw [← Category.assoc, ← R.map_comp, square, R.map_comp, Category.assoc, fixedSquare]

/-- Read the original record with the composite identification θ restricted to K followed by the displayed α. -/
def collapseExpandedDiagramRecords : ExpandedDiagramRecords ι fixed records ⥤ OriginalDiagramRecordFiber ι fixed records where
  obj x := ⟨x.fst, x.snd.snd, (diagramRestriction ι).mapIso x.iso ≪≫ x.snd.iso⟩
  map f := endpointFiberHom (records ⋙ diagramRestriction ι) (Core.mk fixed) f.fst
    (restricted_record_square (diagramRestriction ι) (records.map f.fst) f.snd.fst
      _ _ _ _ f.w (endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) f.snd))
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- Hatted evaluation is the given original record evaluation at the actual composite fixed identification. -/
def expandedDiagramEvaluation {E : Type e}
    (evaluation : OriginalDiagramRecordFiber ι fixed records ⥤ Discrete E) :
    ExpandedDiagramRecords ι fixed records ⥤ Discrete E :=
  collapseExpandedDiagramRecords ι fixed records ⋙ evaluation

/-- The displayed D is strict precisely in D1's original full strict-completion subgroupoid. -/
def IsStrictExpandedDiagram : ObjectProperty (ExpandedDiagramRecords ι fixed records) :=
  fun x => IsStrictDiagramCompletion ι fixed x.snd

/-- Strict hatted records keep all original record and displayed-completion comparisons. -/
abbrev StrictExpandedDiagramRecords := (IsStrictExpandedDiagram ι fixed records).FullSubcategory

/-- Derive inverses using exactly the original full-subcategory category, so evaluated fibers keep its native functors. -/
local instance strictExpandedDiagramRecordsGroupoid : Groupoid (StrictExpandedDiagramRecords ι fixed records) :=
  Groupoid.ofFullyFaithfulToGroupoid
    (𝒞 := ObjectProperty.FullSubcategory.category (IsStrictExpandedDiagram ι fixed records))
    (IsStrictExpandedDiagram ι fixed records).ι (IsStrictExpandedDiagram ι fixed records).fullyFaithfulι

variable (hinj : Function.Injective ι.obj)

/-- Strict replacement retains the original record and postcomposes its θ with the actual whole-diagram D1 comparison. -/
def strictExpandedDiagramObject (x : ExpandedDiagramRecords ι fixed records) : ExpandedDiagramRecords ι fixed records :=
  ⟨x.fst, (diagramStrictification ι fixed hinj x.snd).obj,
    x.iso ≪≫ (diagramCompletionUnderlying ι fixed).mapIso (diagramStrictificationIso ι fixed hinj x.snd)⟩

/-- The whole original object compares with its strict replacement with identity on its record and all witnesses. -/
def strictExpandedDiagramIso (x : ExpandedDiagramRecords ι fixed records) :
    x ≅ strictExpandedDiagramObject ι fixed records hinj x :=
  CategoricalPullback.mkIso (Iso.refl x.fst) (diagramStrictificationIso ι fixed hinj x.snd) (by
    change records.map (𝟙 x.fst) ≫
      (x.iso.hom ≫ (diagramCompletionUnderlying ι fixed).map (diagramStrictificationIso ι fixed hinj x.snd).hom) = _
    rw [CategoryTheory.Functor.map_id]
    exact CategoryTheory.Category.id_comp _)

/-- D1 proves strictness of the displayed actual completion, without imposing it on the original record. -/
theorem strictExpandedDiagramObject_strict (x : ExpandedDiagramRecords ι fixed records) :
    IsStrictExpandedDiagram ι fixed records (strictExpandedDiagramObject ι fixed records hinj x) :=
  (diagramStrictification ι fixed hinj x.snd).property

/-- All original comparisons transport by the actual strictification isomorphisms, preserving their record components. -/
def strictifyExpandedDiagramRecords : ExpandedDiagramRecords ι fixed records ⥤ StrictExpandedDiagramRecords ι fixed records :=
  (IsStrictExpandedDiagram ι fixed records).lift
    ((𝟭 (ExpandedDiagramRecords ι fixed records)).copyObj
      (strictExpandedDiagramObject ι fixed records hinj) (strictExpandedDiagramIso ι fixed records hinj))
    (strictExpandedDiagramObject_strict ι fixed records hinj)

/-- The comparison map is native conjugation, including both displayed fixed identifications. -/
theorem strictifyExpandedDiagramRecords_map {x y : ExpandedDiagramRecords ι fixed records} (f : x ⟶ y) :
    ((strictifyExpandedDiagramRecords ι fixed records hinj).map f).hom =
      (strictExpandedDiagramIso ι fixed records hinj x).inv ≫ f ≫
        (strictExpandedDiagramIso ι fixed records hinj y).hom := rfl

/-- The same original record comparison, hence every original witness loop, survives strictification literally. -/
theorem strictifyExpandedDiagramRecords_record {x y : ExpandedDiagramRecords ι fixed records} (f : x ⟶ y) :
    ((strictifyExpandedDiagramRecords ι fixed records hinj).map f).hom.fst = f.fst := by
  change (𝟙 x.fst) ≫ f.fst ≫ (𝟙 y.fst) = f.fst
  simp only [Category.id_comp, Category.comp_id]

/-- The strict inclusion has the explicitly generated D1 replacement as inverse on all records and comparisons. -/
def expandedDiagramStrictificationEquivalence :
    StrictExpandedDiagramRecords ι fixed records ≌ ExpandedDiagramRecords ι fixed records where
  functor := (IsStrictExpandedDiagram ι fixed records).ι
  inverse := strictifyExpandedDiagramRecords ι fixed records hinj
  unitIso := NatIso.ofComponents (fun x => ObjectProperty.isoMk _ (strictExpandedDiagramIso ι fixed records hinj x.obj)) (by
    intro x y f
    apply ObjectProperty.hom_ext
    change f.hom ≫ (strictExpandedDiagramIso ι fixed records hinj y.obj).hom =
      (strictExpandedDiagramIso ι fixed records hinj x.obj).hom ≫
        ((strictifyExpandedDiagramRecords ι fixed records hinj).map f.hom).hom
    rw [strictifyExpandedDiagramRecords_map]
    exact (Iso.hom_inv_id_assoc (strictExpandedDiagramIso ι fixed records hinj x.obj)
      (f.hom ≫ (strictExpandedDiagramIso ι fixed records hinj y.obj).hom)).symm)
  counitIso := NatIso.ofComponents (fun x => (strictExpandedDiagramIso ι fixed records hinj x).symm) (by
    intro x y f
    change ((strictifyExpandedDiagramRecords ι fixed records hinj).map f).hom ≫
      (strictExpandedDiagramIso ι fixed records hinj y).inv =
        (strictExpandedDiagramIso ι fixed records hinj x).inv ≫ f
    rw [strictifyExpandedDiagramRecords_map]
    simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id])
  functor_unitIso_comp x := (strictExpandedDiagramIso ι fixed records hinj x.obj).hom_inv_id

/-- Evaluated strict hatted records and all evaluated hatted records are equivalent, retaining the same V witness. -/
def evaluatedExpandedDiagramStrictificationEquivalence {E : Type e}
    (evaluation : OriginalDiagramRecordFiber ι fixed records ⥤ Discrete E) (V : Set E) :
    EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙ expandedDiagramEvaluation ι fixed records evaluation) V ≌
      EvaluatedFiber (expandedDiagramEvaluation ι fixed records evaluation) V :=
  evaluatedPresentation (expandedDiagramStrictificationEquivalence ι fixed records hinj)
    (expandedDiagramEvaluation ι fixed records evaluation) V

/-- Forward evaluated strictification preserves the entire original subset value and membership witness. -/
theorem evaluatedExpandedDiagramStrictification_witness {E : Type e}
    (evaluation : OriginalDiagramRecordFiber ι fixed records ⥤ Discrete E) (V : Set E)
    (x : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙ expandedDiagramEvaluation ι fixed records evaluation) V) :
    ((evaluatedExpandedDiagramStrictificationEquivalence ι fixed records hinj evaluation V).functor.obj x).snd = x.snd := rfl

namespace EvaluatedDiagramStrictificationExamples

/-- A span plus its new terminal apex is the actual square shape of Example 8.13. -/
abbrev squareShape := WithTerminal WalkingSpan

/-- The two fixed square edges form the original span subcategory. -/
def inclusion : WalkingSpan ⥤ squareShape := WithTerminal.incl

/-- The original inclusion is object-injective, as required by the actual D1 theorem. -/
theorem inclusion_injective : Function.Injective inclusion.obj := by
  intro x y h
  exact WithTerminal.of.inj h

/-- The independent actual square has Bool at all four vertices and identities on every edge. -/
def square : squareShape ⥤ Type := (Functor.const squareShape).obj Bool

/-- Its actual fixed diagram retains the two original Bool identity edges. -/
def fixedSquare : WalkingSpan ⥤ Type := inclusion ⋙ square

/-- Original records have a nontrivial cyclic witness loop, which the diagram forgetful functor does not identify with an extra object. -/
abbrev WitnessRecords := SingleObj (Multiplicative (ZMod 2))

/-- Each original record independently selects the same actual square; all original witness comparisons are retained. -/
def squareRecords : WitnessRecords ⥤ Core (squareShape ⥤ Type) :=
  (Functor.const WitnessRecords).obj (Core.mk square)

/-- The nonidentity Bool bijection used only in the specified fixed identification. -/
def flip : fixedSquare ≅ fixedSquare :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)) (by
      intro i l f
      funext x
      rfl)

/-- The displayed identity fixed identification gives a genuine strict hatted square record. -/
def plain : ExpandedDiagramRecords inclusion fixedSquare squareRecords :=
  ⟨SingleObj.star _, diagramCompletionObj inclusion fixedSquare square (Iso.refl _), Iso.refl _⟩

/-- The same independent record and actual square may have the nonidentity fixed identification. -/
def twisted : ExpandedDiagramRecords inclusion fixedSquare squareRecords :=
  ⟨SingleObj.star _, diagramCompletionObj inclusion fixedSquare square flip, Iso.refl _⟩

/-- Positive strictness instance for the actual new hatted-square predicate. -/
theorem plain_strict : IsStrictExpandedDiagram inclusion fixedSquare squareRecords plain := ⟨rfl, rfl⟩

/-- The same underlying square with its original flipped α fails strictness. -/
theorem twisted_not_strict : ¬ IsStrictExpandedDiagram inclusion fixedSquare squareRecords twisted := by
  rintro ⟨h, same⟩
  cases h
  have atFalse := congrArg (fun z : inclusion ⋙ square ≅ fixedSquare =>
    z.hom.app WalkingSpan.zero false) same
  change true = false at atFalse
  exact Bool.noConfusion atFalse

/-- Evaluation reads the specified original α at the actual lower-left fixed square vertex. -/
def identificationEvaluation : OriginalDiagramRecordFiber inclusion fixedSquare squareRecords ⥤ Discrete Bool where
  obj x := ⟨x.iso.hom.iso.hom.app WalkingSpan.zero false⟩
  map {x y} f := eqToHom (congrArg Discrete.mk (by
    have natural := endpointFiber_hom_condition (squareRecords ⋙ diagramRestriction inclusion) (Core.mk fixedSquare) f
    have value := congrArg
      (fun g : (squareRecords ⋙ diagramRestriction inclusion).obj x.fst ⟶ Core.mk fixedSquare =>
        g.iso.hom.app WalkingSpan.zero false) natural
    exact value.symm))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The identity α evaluates to the original false point. -/
theorem plain_evaluation :
    ((expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation).obj plain).as = false := rfl

/-- Changing only α changes the actual hatted evaluation to true. -/
theorem twisted_evaluation :
    ((expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation).obj twisted).as = true := rfl

/-- The actual original cyclic witness gives a nonidentity hatted comparison of the same square. -/
def witnessLoop : plain ⟶ plain :=
  ⟨Multiplicative.ofAdd (1 : ZMod 2), 𝟙 _, by simp [squareRecords]⟩

/-- The record component is genuinely nontrivial before strictification. -/
theorem witnessLoop_nonidentity : witnessLoop ≠ 𝟙 plain := by
  intro same
  have value := congrArg (fun f : plain ⟶ plain => Multiplicative.toAdd f.fst) same
  change (1 : ZMod 2) = 0 at value
  exact one_ne_zero value

/-- The whole original nontrivial witness loop remains nontrivial in the actual strict completion presentation. -/
theorem strict_witnessLoop_nonidentity :
    (strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map witnessLoop ≠ 𝟙 _ := by
  intro same
  have sameMaps := same.trans
    ((strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map_id plain).symm
  have value := congrArg
    (fun f : (strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).obj plain ⟶
        (strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).obj plain => f.hom.fst) sameMaps
  change ((strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map witnessLoop).hom.fst =
    ((strictifyExpandedDiagramRecords inclusion fixedSquare squareRecords inclusion_injective).map (𝟙 plain)).hom.fst at value
  simp only [strictifyExpandedDiagramRecords_record] at value
  have point := congrArg Multiplicative.toAdd value
  change (1 : ZMod 2) = 0 at point
  exact one_ne_zero point

end EvaluatedDiagramStrictificationExamples
end SHIGURE.ConstrainedChanges
