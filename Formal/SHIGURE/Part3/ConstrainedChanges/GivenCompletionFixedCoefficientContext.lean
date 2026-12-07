import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorShapePresentation

/-! # Fixed completion selectors over the two actual coefficient and context routes

## Implementation notes

Definition 8.11 fixes a subdiagram with its identification. Each route transports
that identification at both steps. The associators put the two transported fixed
diagrams in the parenthesization of the composite semantic functors. Whiskering
`chi` with the fixed diagram then puts both records over the same fixed diagram,
as required by the strict restoration of §8.3. The comparison of the two composed
semantic functors is the middle isomorphism in this construction. Using it inside
the sequential comparison also records how each intermediate identification was
transported. The concrete Copying example uses that middle comparison directly
after composing the semantic functors.
-/

universe j hj k hk a ha b hb d hd t ht c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  {D : Type d} [Category.{hd} D] {T : Type t} [Category.{ht} T]
  {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)
  (restrictR : A ⥤ B) (coefficientU : B ⥤ T) (coefficientV : A ⥤ D) (restrictS : D ⥤ T)
  (chi : restrictR ⋙ coefficientU ≅ coefficientV ⋙ restrictS)

local notation "restrictThenCoefficient" =>
  (diagramCompletionPostcompose ι fixed restrictR ⋙
    diagramCompletionPostcompose ι (fixed ⋙ restrictR) coefficientU)
local notation "coefficientThenRestrict" =>
  (diagramCompletionPostcompose ι fixed coefficientV ⋙
    diagramCompletionPostcompose ι (fixed ⋙ coefficientV) restrictS)
local notation "alignLeft" =>
  (diagramCompletionChangeFixed ι (Functor.associator fixed restrictR coefficientU))
local notation "alignRight" =>
  (diagramCompletionChangeFixed ι (Functor.associator fixed coefficientV restrictS))
local notation "alignChi" =>
  (diagramCompletionChangeFixed ι (Functor.isoWhiskerLeft fixed chi))

/-- Compare the two successive transports on the same original records and fixed identification. -/
def givenCompletionFixedCoefficientContextRecords :
    records ⋙ ((restrictThenCoefficient ⋙ alignLeft) ⋙ alignChi) ≅
      records ⋙ (coefficientThenRestrict ⋙ alignRight) :=
  Functor.isoWhiskerLeft records
    (Functor.isoWhiskerRight
      (diagramCompletionPostcomposeComp ι fixed restrictR coefficientU) alignChi ≪≫
      diagramCompletionPostcomposeIso ι fixed chi ≪≫
      (diagramCompletionPostcomposeComp ι fixed coefficientV restrictS).symm)

variable (hinj : Function.Injective ι.obj)
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Restore the same independently selected record on both routes, using the actual χ in the gluing. -/
def givenCompletionFixedCoefficientContextRestoration :=
  givenCompletionSelectorRecordComparison_restoration ι
    (fixed ⋙ (coefficientV ⋙ restrictS)) evaluation selector
    (givenCompletionFixedCoefficientContextRecords ι fixed records restrictR coefficientU
      coefficientV restrictS chi) hinj

end SHIGURE.ConstrainedChanges
end
