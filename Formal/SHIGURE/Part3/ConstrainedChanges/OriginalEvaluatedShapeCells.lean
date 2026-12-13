import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalEvaluatedCompletionShapeFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorShapePresentation

/-! # Identity, composition and presentation of original evaluated shape restriction -/

universe b hb j hj k hk j' hj' k' hk' j'' hj'' k'' hk'' u v c hc e w a ha u' v'
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{hb} B] (anchor : CompletionCoefficientAnchor B)
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ M.obj (.mk anchor.base))
  (H : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  [∀ S : B, IsGroupoid (H.obj (.mk S))]
  (readout : FamilyComparison H (diagramGroupoidFamily M J))

/-- Use the record readout and anchored fixed diagram to track the original endpoint family through
shape restrictions in Theorem 8.12. -/
private abbrev originalEndpoint := basedDiagramRecordEndpointFamily anchor M H readout ι fixed

/-- Transport the fixed diagram along the anchor arrow before checking identity and composite
restrictions in Theorem 8.12. -/
private abbrev originalFixedAt (S : B) : K ⥤ M.obj (.mk S) :=
  fixed ⋙ Cat.Hom.toFunctor (M.map (Quiver.Hom.toLoc (anchor.arrow S)))

variable (E : B ⥤ Type e) (W : B ⥤ Type w)
  (evaluation : FamilyComparison (originalEndpoint anchor M ι fixed H readout)
    (discreteValueFamily E))
  (selector : FamilyComparison (discreteValueFamily W) (discreteValueFamily E))

/-- Read the original evaluated record as a completion, with the original
coefficient action and independent fixed identification. -/
def originalEvaluatedCompletionReadout :=
  (twoPullbackFirstProjection _ _ _ evaluation selector).comp
    (basedOriginalCompletionReadout anchor M ι fixed H readout)

/-- Identity shape restriction retains the actual evaluated H/ev/V source. -/
def originalEvaluatedCompletionShapeIdentity (S : B) :=
  let records := (originalEvaluatedCompletionReadout
    anchor M ι fixed H readout E W evaluation selector).app S
  Functor.isoWhiskerLeft records
      (diagramCompletionShapeRestrictionId ι (originalFixedAt anchor M fixed S)) ≪≫
    Functor.rightUnitor records

variable {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (square : l ⋙ ι ≅ ι' ⋙ L)
  {J'' : Type j''} [Category.{hj''} J''] {K'' : Type k''} [Category.{hk''} K'']
  (ι'' : K'' ⥤ J'') (L' : J'' ⥤ J') (l' : K'' ⥤ K') (square' : l' ⋙ ι' ≅ ι'' ⋙ L')

/-- Composite shape restriction uses the same original evaluated source
and the actual fixed-diagram associator on every original comparison. -/
def originalEvaluatedCompletionShapeComposition (S : B) :=
  Functor.isoWhiskerLeft
    ((originalEvaluatedCompletionReadout anchor M ι fixed H readout E W evaluation selector).app S)
    (diagramCompletionShapeRestrictionComp ι ι' ι'' L l square L' l' square'
      (originalFixedAt anchor M fixed S))

section Presentation

variable {A : Type a} [Category.{ha} A] (S : B)
  (F : M.obj (.mk S) ≌ A)
  {fixed' : K ⥤ A} (delta : originalFixedAt anchor M fixed S ⋙ F.functor ≅ fixed')

/-- Shape restriction and change of meaning commute on the same original
evaluated records, including their outer alpha and all original comparisons. -/
def originalEvaluatedCompletionShapePresentation :=
  Functor.isoWhiskerLeft
    ((originalEvaluatedCompletionReadout anchor M ι fixed H readout E W evaluation selector).app S)
    (actualDiagramPresentationShapeComparison ι ι' L l square
      (originalFixedAt anchor M fixed S) F delta)

/-- The identity semantic equivalence retains the same evaluated original completion. -/
def originalEvaluatedCompletionPresentationIdentity :=
  let records := (originalEvaluatedCompletionReadout
    anchor M ι fixed H readout E W evaluation selector).app S
  Functor.isoWhiskerLeft records
      (actualDiagramPresentationIdentity ι (originalFixedAt anchor M fixed S)) ≪≫
    Functor.rightUnitor records

variable {A' : Type u'} [Category.{v'} A'] (G : A ≌ A') {fixed'' : K ⥤ A'}
  (epsilon : fixed' ⋙ G.functor ≅ fixed'')

/-- Successive presentation changes on the same evaluated original source
retain the fixed comparisons induced by the two original semantic equivalences. -/
def originalEvaluatedCompletionPresentationComposition :=
  Functor.isoWhiskerLeft
    ((originalEvaluatedCompletionReadout anchor M ι fixed H readout E W evaluation selector).app S)
    (actualDiagramPresentationComposition ι (originalFixedAt anchor M fixed S)
      F delta G epsilon)

/-- Use the original endpoint groupoid when displaying the same record and selector. -/
local instance originalEndpointGroupoid (T : B) :
    Groupoid ((originalEndpoint anchor M ι fixed H readout).obj (.mk T)) :=
  let left : H.obj (.mk T) ⥤ (diagramGroupoidFamily M K).obj (.mk T) :=
    (readout.comp (diagramRestrictionFamilyComparison M J ι)).app T
  let right : Discrete PUnit.{1} ⥤ (diagramGroupoidFamily M K).obj (.mk T) :=
    (basedCompletionRealizationPoint anchor (diagramGroupoidFamily M K) (Core.mk fixed)).app T
  categoricalPullbackGroupoid left right

/-- The actual presentation equivalence changes the same original admitted
completion, evaluation and arbitrary selector before restoring its strict display. -/
def originalBasedEvaluatedPresentationChange (hinj : Function.Injective ι.obj) :=
  givenCompletionSelectorPresentation ι (originalFixedAt anchor M fixed S)
    ((basedOriginalCompletionReadout anchor M ι fixed H readout).app S)
    F delta hinj (evaluation.app S) (selector.app S)

/-- Compare shape and presentation on the actual strict evaluation of the
same original H, ev and V. The original shape/meaning cell acts on the
strict display's identification on both routes. -/
def originalBasedEvaluatedStrictShapePresentation :=
  givenCompletionStrictSelectorShapePresentation ι (originalFixedAt anchor M fixed S)
    ((basedOriginalCompletionReadout anchor M ι fixed H readout).app S)
    (evaluation.app S) (selector.app S) ι' L l square F delta

/-- The two actual strict routes agree after comparing their final fixed
identification, while still reading the same coefficient-based H/ev/V. -/
def originalBasedEvaluatedStrictShapePresentationPasting
    (hinj : Function.Injective ι.obj) (hinj' : Function.Injective ι'.obj) :=
  givenCompletionStrictSelectorShapePresentationPasting ι (originalFixedAt anchor M fixed S)
    ((basedOriginalCompletionReadout anchor M ι fixed H readout).app S)
    ι' L l square F delta hinj hinj' (evaluation.app S) (selector.app S)

end Presentation
end SHIGURE.ConstrainedChanges
end
