import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorRecordComparison

/-! # Shape and meaning cells on the actual evaluated strict completion -/

universe j hj k hk j' hj' k' hk' j'' hj'' k'' hk'' a ha b hb d hd c hc v hv w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)
  {E : Type v} [Category.{hv} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The shape unit acts on the displayed completion over the same original
record and selector, through the original fixed identification. -/
def givenCompletionStrictSelectorShapeIdentity :=
  givenCompletionSelectorRecordComparison ι fixed evaluation selector
    (Functor.isoWhiskerLeft records (diagramCompletionShapeRestrictionId ι fixed) ≪≫
      Functor.rightUnitor records)

/-- The meaning unit acts on the actual strict selector display. -/
def givenCompletionStrictSelectorPresentationIdentity :=
  givenCompletionSelectorRecordComparison ι fixed evaluation selector
    (givenCompletionPresentedRecords_identity ι fixed records)

section Shape
variable {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (shape : l ⋙ ι ≅ ι' ⋙ L)

/-- The actual shape/meaning comparison lies inside the displayed gluing.
Both sides retain the H-record, its evaluation and the independent witness. -/
def givenCompletionStrictSelectorShapePresentation
    {B : Type b} [Category.{hb} B] (F : A ≌ B) {fixed' : K ⥤ B} (δ : fixed ⋙ F.functor ≅ fixed') :=
  givenCompletionSelectorRecordComparison ι' (l ⋙ fixed') evaluation selector
    (givenCompletionPresentedRecords_shape ι fixed records F δ ι' L l shape)

variable {J'' : Type j''} [Category.{hj''} J''] {K'' : Type k''} [Category.{hk''} K'']
  (ι'' : K'' ⥤ J'') (L' : J'' ⥤ J') (l' : K'' ⥤ K') (shape' : l' ⋙ ι' ≅ ι'' ⋙ L')

/-- The shape compositor lifts the original fixed-diagram associator to the
strict selector display and works on every original comparison. -/
def givenCompletionStrictSelectorShapeComposition :=
  givenCompletionSelectorRecordComparison ι'' (l' ⋙ (l ⋙ fixed)) evaluation selector
    (Functor.isoWhiskerLeft records
      (diagramCompletionShapeRestrictionComp ι ι' ι'' L l shape L' l' shape' fixed))

end Shape

/-- The meaning compositor lifts the actual comparison of successively
transported fixed diagrams through both strict selector displays. -/
def givenCompletionStrictSelectorPresentationComposition
    {B : Type b} [Category.{hb} B] (F : A ≌ B) {fixed' : K ⥤ B} (δ : fixed ⋙ F.functor ≅ fixed')
    {D : Type d} [Category.{hd} D] (G : B ≌ D) {fixed'' : K ⥤ D} (ε : fixed' ⋙ G.functor ≅ fixed'') :=
  givenCompletionSelectorRecordComparison ι fixed'' evaluation selector
    (givenCompletionPresentedRecords_composition ι fixed records F δ G ε)

end SHIGURE.ConstrainedChanges
end
