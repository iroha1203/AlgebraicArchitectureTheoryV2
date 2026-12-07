import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionStrictSelectorShapeCells

/-! # Pasting the actual displayed shape and meaning transitions -/

universe j hj k hk j' hj' k' hk' j'' hj'' k'' hk'' a ha b hb c hc d hd e he w hw x hx y hy z hz t ht
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

private def evaluateRestoreComposition
    {T : Type t} [Category.{ht} T] {X : Type x} [Category.{hx} X]
    {Y : Type y} [Category.{hy} Y] {Z : Type z} [Category.{hz} Z]
    (first : X ≌ T) (middle : Y ≌ T) (last : Z ≌ T) :
    (first.trans middle.symm).functor ⋙ (middle.trans last.symm).functor ≅
      first.functor ⋙ last.inverse :=
  Functor.associator first.functor middle.inverse (middle.functor ⋙ last.inverse) ≪≫
    Functor.isoWhiskerLeft first.functor
      ((Functor.associator middle.inverse middle.functor last.inverse).symm ≪≫
        Functor.isoWhiskerRight middle.counitIso last.inverse ≪≫ Functor.leftUnitor last.inverse)

section Pasting
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  {E : Type e} [Category.{he} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

variable {X : Type x} [Category.{hx} X] {Y : Type y} [Category.{hy} Y]
  {Z : Type z} [Category.{hz} Z]
  (original : X ≌ CategoricalPullback evaluation selector)
  (shaped : Y ≌ CategoricalPullback evaluation selector)
  (presented : Z ≌ CategoricalPullback evaluation selector)

variable (ι : K ⥤ J) (fixed : K ⥤ A)
  {leftRecords rightRecords : C ⥤ DiagramCompletion ι fixed}
  (actualComparison : leftRecords ≅ rightRecords) (hinj : Function.Injective ι.obj)

local notation "leftDisplay" =>
  givenCompletionSelectorStrictification ι fixed leftRecords hinj evaluation selector
local notation "rightDisplay" =>
  givenCompletionSelectorStrictification ι fixed rightRecords hinj evaluation selector
local notation "compareDisplay" =>
  givenCompletionSelectorRecordComparison ι fixed evaluation selector actualComparison

private def actualSelectorDisplayPasting :
    ((original.trans shaped.symm).functor ⋙ (shaped.trans (leftDisplay).symm).functor) ⋙ compareDisplay ≅
      (original.trans presented.symm).functor ⋙ (presented.trans (rightDisplay).symm).functor :=
  Functor.isoWhiskerRight (evaluateRestoreComposition original shaped leftDisplay) compareDisplay ≪≫
    Functor.associator original.functor (leftDisplay).inverse compareDisplay ≪≫
    Functor.isoWhiskerLeft original.functor
      (givenCompletionSelectorRecordComparison_restoration ι fixed evaluation selector actualComparison hinj) ≪≫
    (evaluateRestoreComposition original presented rightDisplay).symm

end Pasting

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (shape : l ⋙ ι ≅ ι' ⋙ L)
  {B : Type b} [Category.{hb} B] (F : A ≌ B) {fixed' : K ⥤ B} (δ : fixed ⋙ F.functor ≅ fixed')
  (hinj : Function.Injective ι.obj) (hinj' : Function.Injective ι'.obj)
  {E : Type e} [Category.{he} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Compare the two composites on actual strict H/ev/V displays. The left
route first restricts shape and then presents the smaller diagram. The
right route presents the original diagram and then restricts it. The
specified shape/meaning comparison aligns the two actual final displays. -/
def givenCompletionStrictSelectorShapePresentationPasting :=
  actualSelectorDisplayPasting evaluation selector
    (givenCompletionSelectorStrictification ι fixed records hinj evaluation selector)
    (givenCompletionSelectorStrictification ι' (l ⋙ fixed)
      (givenCompletionRestrictedRecords ι fixed records ι' L l shape) hinj' evaluation selector)
    (givenCompletionSelectorStrictification ι fixed'
      (givenCompletionPresentedRecords ι fixed records F δ) hinj evaluation selector)
    ι' (l ⋙ fixed') (givenCompletionPresentedRecords_shape ι fixed records F δ ι' L l shape) hinj'

section UnitsAndComposition
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)
  (hinj : Function.Injective ι.obj)
  {E : Type e} [Category.{he} E] {W : Type w} [Category.{hw} W]
  (evaluation : C ⥤ E) (selector : W ⥤ E)

private def actualSelectorDisplayUnit {R : C ⥤ DiagramCompletion ι fixed} (comparison : R ≅ records) :=
  let original := givenCompletionSelectorStrictification ι fixed records hinj evaluation selector
  let same := givenCompletionSelectorStrictification ι fixed R hinj evaluation selector
  let align := givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison
  Functor.associator original.functor same.inverse align ≪≫
    Functor.isoWhiskerLeft original.functor
      (givenCompletionSelectorRecordComparison_restoration ι fixed evaluation selector comparison hinj) ≪≫
    original.unitIso.symm

/-- After comparing the fixed identification, identity shape restriction is
naturally isomorphic to the identity on the original strict selector display. -/
def givenCompletionStrictSelectorShapeUnit :=
  actualSelectorDisplayUnit ι fixed records hinj evaluation selector
    (Functor.isoWhiskerLeft records (diagramCompletionShapeRestrictionId ι fixed) ≪≫
      Functor.rightUnitor records)

/-- The actual identity meaning change is naturally isomorphic to the
identity on the original strict selector display. -/
def givenCompletionStrictSelectorPresentationUnit :=
  actualSelectorDisplayUnit ι fixed records hinj evaluation selector
    (givenCompletionPresentedRecords_identity ι fixed records)

private abbrev rawStrictReader :=
  givenCompletionSelectorStrictification ι fixed records hinj evaluation selector

private def actualSelectorDisplayComposition {J' : Type j'} [Category.{hj'} J']
    {K' : Type k'} [Category.{hk'} K'] (ι' : K' ⥤ J') {A' : Type b} [Category.{hb} A']
    (fixed' : K' ⥤ A') {R T : C ⥤ DiagramCompletion ι' fixed'} (comparison : R ≅ T)
    (hinj' : Function.Injective ι'.obj)
    {P : Type y} [Category.{hy} P] (middle : P ≌ CategoricalPullback evaluation selector) :=
  let raw := rawStrictReader ι fixed records hinj evaluation selector
  let composite := givenCompletionSelectorStrictification ι' fixed' R hinj' evaluation selector
  let sequential := givenCompletionSelectorStrictification ι' fixed' T hinj' evaluation selector
  let align := givenCompletionSelectorRecordComparison ι' fixed' evaluation selector comparison
  Functor.associator raw.functor composite.inverse align ≪≫
    Functor.isoWhiskerLeft raw.functor
      (givenCompletionSelectorRecordComparison_restoration ι' fixed' evaluation selector comparison hinj') ≪≫
    (evaluateRestoreComposition raw middle sequential).symm

/-- Composite shape restriction and successive shape restrictions compare
as actual functors on the same original strict selector display. -/
def givenCompletionStrictSelectorShapeCompositor
    {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
    (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (shape : l ⋙ ι ≅ ι' ⋙ L)
    (hinj' : Function.Injective ι'.obj)
    {J'' : Type j''} [Category.{hj''} J''] {K'' : Type k''} [Category.{hk''} K'']
    (ι'' : K'' ⥤ J'') (L' : J'' ⥤ J') (l' : K'' ⥤ K') (shape' : l' ⋙ ι' ≅ ι'' ⋙ L')
    (hinj'' : Function.Injective ι''.obj) :=
  actualSelectorDisplayComposition ι fixed records hinj evaluation selector ι'' (l' ⋙ (l ⋙ fixed))
    (Functor.isoWhiskerLeft records
      (diagramCompletionShapeRestrictionComp ι ι' ι'' L l shape L' l' shape' fixed)) hinj''
    (givenCompletionSelectorStrictification ι' (l ⋙ fixed)
      (givenCompletionRestrictedRecords ι fixed records ι' L l shape) hinj' evaluation selector)

/-- Composite meaning equivalence and successive meaning equivalences
compare on the same original strict selector display. -/
def givenCompletionStrictSelectorPresentationCompositor
    {B : Type d} [Category.{hd} B] (F : A ≌ B) {fixed' : K ⥤ B} (δ : fixed ⋙ F.functor ≅ fixed')
    {D : Type b} [Category.{hb} D] (G : B ≌ D) {fixed'' : K ⥤ D} (ε : fixed' ⋙ G.functor ≅ fixed'') :=
  actualSelectorDisplayComposition ι fixed records hinj evaluation selector ι fixed''
    (givenCompletionPresentedRecords_composition ι fixed records F δ G ε).symm hinj
    (givenCompletionSelectorStrictification ι fixed'
      (givenCompletionPresentedRecords ι fixed records F δ) hinj evaluation selector)

end UnitsAndComposition

end SHIGURE.ConstrainedChanges
end
