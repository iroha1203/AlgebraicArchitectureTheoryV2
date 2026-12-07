import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramJointSelectorPresentation

/-! # Original admitted completion records and arbitrary selector witnesses -/

universe j hj k hk a ha b hb c hc e he w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits
attribute [local instance] givenStrictCompletionGroupoid givenCompletionDisplayGroupoid

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)

/-- Read the same admitted completion with the whole native meaning functor
applied to its diagram, fixed identification, and every comparison. -/
def givenCompletionTransportedRecords (H : A ⥤ B) :
    C ⥤ DiagramCompletion ι (fixed ⋙ H) :=
  records ⋙ diagramCompletionPostcompose ι fixed H

/-- The original fixed identification is transported at every fixed vertex. -/
theorem givenCompletionTransportedRecords_fixed (H : A ⥤ B) (x : C) (q : K) :
    (fixedIdentification ι (fixed ⋙ H)
      ((givenCompletionTransportedRecords ι fixed records H).obj x)).hom.app q =
      H.map ((fixedIdentification ι fixed (records.obj x)).hom.app q) :=
  diagramCompletionPostcompose_fixed ι fixed H (records.obj x) q

/-- Ordinary primitive arrows are kept as the actual images under the same
native meaning functor. -/
theorem givenCompletionTransportedRecords_edge (H : A ⥤ B)
    (x : C) {v w : J} (f : v ⟶ w) :
    ((givenCompletionTransportedRecords ι fixed records H).obj x).fst.of.map f =
      H.map ((records.obj x).fst.of.map f) := rfl

/-- Every original admitted comparison still reads as the full whiskered
natural isomorphism in the transported completion. -/
theorem givenCompletionTransportedRecords_comparison (H : A ⥤ B) {x y : C} (f : x ⟶ y) :
    ((givenCompletionTransportedRecords ι fixed records H).map f).fst.iso =
      CategoryTheory.Functor.isoWhiskerRight (records.map f).fst.iso H :=
  diagramCompletionPostcompose_map ι fixed H (records.map f)

section Selectors
variable {E : Type e} [Category.{he} E] {W : Type w} [Category.{hw} W]
  (hinj : Function.Injective ι.obj) (evaluation : C ⥤ E) (selector : W ⥤ E)

local notation "strictEvaluation" =>
  (CategoricalPullback.π₁ records
    (ObjectProperty.ι (IsStrictDiagramCompletion ι fixed)) ⋙ evaluation)

/-- Strictify original completion readers with their full selector objects
and maps. The original witness can itself include the fixed identification. -/
def givenCompletionSelectorStrictification :
    CategoricalPullback strictEvaluation selector ≌ CategoricalPullback evaluation selector :=
  NativeDecoratedTransport.nativeJointEvaluatedPresentation
    (givenCompletionStrictification ι fixed records hinj) evaluation selector

/-- Apply meaning transport to the same admitted record and regenerate the
strict display, preserving the original evaluation and selector. -/
def givenCompletionSelectorTransport (H : A ⥤ B) :=
  (givenCompletionSelectorStrictification ι fixed records hinj evaluation selector).trans
    (givenCompletionSelectorStrictification ι (fixed ⋙ H)
      (givenCompletionTransportedRecords ι fixed records H) hinj evaluation selector).symm

/-- The transported display retains the same admitted record and witness object. -/
theorem givenCompletionSelectorTransport_record_witness (H : A ⥤ B)
    (x : CategoricalPullback strictEvaluation selector) :
    let y := (givenCompletionSelectorTransport ι fixed records hinj
      evaluation selector H).functor.obj x
    y.fst.fst = x.fst.fst ∧ y.snd = x.snd :=
  ⟨rfl, rfl⟩

/-- Both sides retain the full original comparison on records and on selectors. -/
theorem givenCompletionSelectorTransport_map (H : A ⥤ B)
    {x y : CategoricalPullback strictEvaluation selector} (f : x ⟶ y) :
    let g := (givenCompletionSelectorTransport ι fixed records hinj
      evaluation selector H).functor.map f
    g.fst.fst = f.fst.fst ∧ g.snd = f.snd :=
  ⟨rfl, rfl⟩

end Selectors
end SHIGURE.ConstrainedChanges
end
