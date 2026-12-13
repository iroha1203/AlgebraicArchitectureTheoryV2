import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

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

/-- Collapse the inner pullback after mapping the outer identification along its first leg. -/
def collapseNestedDiagramRecords {C A M D : Type*}
    [Category* C] [Category* A] [Category* M] [Category* D]
    (Φ : C ⥤ A) (P : A ⥤ M) (Q : D ⥤ M) :
    CategoricalPullback Φ (CategoricalPullback.π₁ P Q) ⥤ CategoricalPullback (Φ ⋙ P) Q where
  obj x := ⟨x.fst, x.snd.snd, P.mapIso x.iso ≪≫ x.snd.iso⟩
  map {X Y} f := ⟨f.fst, f.snd.snd, by
    change P.map (Φ.map f.fst) ≫ (P.map _ ≫ _) = (P.map _ ≫ _) ≫ _
    rw [← CategoryTheory.Category.assoc, ← P.map_comp, f.w, P.map_comp, CategoryTheory.Category.assoc]
    change P.map X.iso.hom ≫ (P.map f.snd.fst ≫ Y.snd.iso.hom) =
      (P.map X.iso.hom ≫ X.snd.iso.hom) ≫ Q.map f.snd.snd
    rw [f.snd.w, ← CategoryTheory.Category.assoc]⟩
  map_id _ := CategoricalPullback.hom_ext rfl rfl
  map_comp _ _ := CategoricalPullback.hom_ext rfl rfl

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

/-- Read the original record with the composite identification θ restricted to K followed by the displayed α. -/
def collapseExpandedDiagramRecords :
    ExpandedDiagramRecords ι fixed records ⥤ OriginalDiagramRecordFiber ι fixed records :=
  collapseNestedDiagramRecords records (diagramRestriction ι) (Functor.fromPUnit (Core.mk fixed))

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

end SHIGURE.ConstrainedChanges
