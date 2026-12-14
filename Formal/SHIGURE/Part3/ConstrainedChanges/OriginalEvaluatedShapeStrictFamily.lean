import Formal.SHIGURE.Part3.ConstrainedChanges.BasedDiagramCompletionPoint
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalCompletionRecordSelector
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorShapePresentation

/-! # Coefficient and context transport of restricted evaluated displays -/

universe b hb j hj k hk j' hj' k' hk' u v c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section Display
variable {B : Type b} [Category.{hb} B] (anchor : CompletionCoefficientAnchor B)
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ M.obj (.mk anchor.base))
  (H : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  [∀ S : B, IsGroupoid (H.obj (.mk S))]
  (readout : FamilyComparison H (diagramGroupoidFamily M J))
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (square : l ⋙ ι ≅ ι' ⋙ L)
  (hinj' : Function.Injective ι'.obj)

local notation "endpoint" => basedDiagramRecordEndpointFamily anchor M H readout ι fixed
/-- Use the anchor arrow to place the given fixed diagram over the chosen coefficient before
restricting its shape in Theorem 8.12. -/
private abbrev shapeFixedAt (S : B) : K ⥤ M.obj (.mk S) :=
  fixed ⋙ Cat.Hom.toFunctor (M.map (Quiver.Hom.toLoc (anchor.arrow S)))

/-- Keep the original groupoid on admitted records at each test coefficient. -/
local instance originalShapeRecordGroupoid (S : B) : Groupoid (H.obj (.mk S)) :=
  @Groupoid.ofIsGroupoid (H.obj (.mk S)) (Cat.str (H.obj (.mk S))) inferInstance

/-- Keep the original groupoid structure on the endpoint record family. -/
local instance originalShapeEndpointGroupoid (S : B) : Groupoid ((endpoint).obj (.mk S)) :=
  let left : H.obj (.mk S) ⥤ (diagramGroupoidFamily M K).obj (.mk S) :=
    (readout.comp (diagramRestrictionFamilyComparison M J ι)).app S
  let right : Discrete PUnit.{1} ⥤ (diagramGroupoidFamily M K).obj (.mk S) :=
    (basedCompletionRealizationPoint anchor (diagramGroupoidFamily M K) (Core.mk fixed)).app S
  categoricalPullbackGroupoid left right

/-- Read the actual original completion before restricting its entire
diagram and fixed identification along the specified shape square. -/
def originalBasedShapeCompletionReader (S : B) :
    (endpoint).obj (.mk S) ⥤ DiagramCompletion ι' (l ⋙ (shapeFixedAt anchor M fixed S)) :=
  givenCompletionRestrictedRecords ι (shapeFixedAt anchor M fixed S)
    (originalDiagramRecordCompletionReader ι (shapeFixedAt anchor M fixed S) (readout.app S)) ι' L l square

/-- The retained fixed component is the original alpha component,
preceded by the diagram's actual inverse shape comparison. -/
theorem originalBasedShapeCompletionReader_identification (S : B)
    (x : (endpoint).obj (.mk S)) (q : K') :
    (fixedIdentification ι' (l ⋙ (shapeFixedAt anchor M fixed S))
      ((originalBasedShapeCompletionReader anchor M ι fixed H readout ι' L l square S).obj x)
    ).hom.app q =
      ((readout.app S).obj x.fst).of.map (square.inv.app q) ≫ x.iso.hom.iso.hom.app (l.obj q) :=
  givenCompletionRestrictedRecords_identification ι (shapeFixedAt anchor M fixed S)
    (originalDiagramRecordCompletionReader ι (shapeFixedAt anchor M fixed S) (readout.app S)) ι' L l square x q

/-- The original admitted record and its whole original fixed
identification are retained behind the smaller strict display. -/
def originalBasedShapeGivenStrictification (S : B) :
    GivenCompletionStrictDisplay (C := (endpoint).obj (.mk S)) ι'
      (l ⋙ shapeFixedAt anchor M fixed S)
      (originalBasedShapeCompletionReader anchor M ι fixed H readout ι' L l square S) ≌
        (endpoint).obj (.mk S) :=
  givenCompletionStrictification (C := (endpoint).obj (.mk S)) ι'
    (l ⋙ shapeFixedAt anchor M fixed S)
    (originalBasedShapeCompletionReader anchor M ι fixed H readout ι' L l square S) hinj'

/-- This presentation of the same original endpoint is one of the two
actual equivalences supplied to the joint evaluated-family constructor. -/
def originalBasedShapeStrictDisplay (S : B) : Cat :=
  Cat.of (GivenCompletionStrictDisplay (C := (endpoint).obj (.mk S)) ι'
    (l ⋙ shapeFixedAt anchor M fixed S)
    (originalBasedShapeCompletionReader anchor M ι fixed H readout ι' L l square S))

end Display
end SHIGURE.ConstrainedChanges
end
