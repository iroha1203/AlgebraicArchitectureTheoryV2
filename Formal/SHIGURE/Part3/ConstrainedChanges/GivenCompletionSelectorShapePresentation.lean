import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionPresentationResponse

/-! # Shape and meaning transport of the same original selector -/

section

universe j hj k hk j' hj' k' hk' a ha b hb c hc ev hev w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ DiagramCompletion ι fixed)

section Shape
variable {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (square : l ⋙ ι ≅ ι' ⋙ L)

/-- Restriction acts on the completion already supplied by the original
admitted record, including its independent fixed identification. -/
def givenCompletionRestrictedRecords : C ⥤ DiagramCompletion ι' (l ⋙ fixed) :=
  records ⋙ diagramCompletionShapeRestriction ι ι' L l square fixed

/-- The original fixed identification is read at the same retained vertex,
with the given actual shape comparison. -/
theorem givenCompletionRestrictedRecords_identification (x : C) (v : K') :
    (fixedIdentification ι' (l ⋙ fixed)
      ((givenCompletionRestrictedRecords ι fixed records ι' L l square).obj x)).hom.app v =
      (records.obj x).fst.of.map (square.inv.app v) ≫
        (fixedIdentification ι fixed (records.obj x)).hom.app (l.obj v) :=
  diagramCompletionShapeRestriction_fixed ι ι' L l square fixed (records.obj x) v

variable {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (hinj : Function.Injective ι.obj) (hinj' : Function.Injective ι'.obj)
  (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- Shape restriction of the displayed completion retains the same original
admitted record and arbitrary selector before restoring the strict display. -/
def givenCompletionSelectorShapeRestriction :=
  (givenCompletionSelectorStrictification ι fixed records hinj evaluation selector).trans
    (givenCompletionSelectorStrictification ι' (l ⋙ fixed)
      (givenCompletionRestrictedRecords ι fixed records ι' L l square)
      hinj' evaluation selector).symm

end Shape

section Presentation
variable {B : Type b} [Category.{hb} B] (F : A ≌ B)
  {fixed' : K ⥤ B} (δ : fixed ⋙ F.functor ≅ fixed')
  {E : Type ev} [Category.{hev} E] {W : Type w} [Category.{hw} W]
  (hinj : Function.Injective ι.obj) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- An actual meaning equivalence transports the complete original record
reader before restoring the strict display over the same arbitrary selector. -/
def givenCompletionSelectorPresentation :=
  (givenCompletionSelectorStrictification ι fixed records hinj evaluation selector).trans
    (givenCompletionSelectorStrictification ι fixed'
      (givenCompletionPresentedRecords ι fixed records F δ) hinj evaluation selector).symm

end Presentation
end SHIGURE.ConstrainedChanges
end

end

/-! # Lift an original record comparison to the actual strict selector displays -/

section

universe j hj k hk a ha c hc v hv w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits NativeDecoratedTransport

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A)
  {records₀ records₁ : C ⥤ DiagramCompletion ι fixed}

private abbrev strictInclusion := (IsStrictDiagramCompletion ι fixed).ι

private def changeGivenCompletionDisplay (comparison : records₀ ≅ records₁) :
    GivenCompletionStrictDisplay ι fixed records₀ ⥤
      GivenCompletionStrictDisplay ι fixed records₁ :=
  pullbackMap (𝟭 C) (𝟭 (DiagramCompletion ι fixed))
    (𝟭 (StrictDiagramCompletion ι fixed))
    (Functor.leftUnitor records₁ ≪≫ comparison.symm ≪≫ (Functor.rightUnitor records₀).symm)
    (Iso.refl (strictInclusion ι fixed))

variable {E : Type v} [Category.{hv} E] {W : Type w} [Category.{hw} W]
    (evaluation : C ⥤ E) (selector : W ⥤ E)

abbrev givenCompletionSelectorDisplay (records : C ⥤ DiagramCompletion ι fixed) :=
  CategoricalPullback (CategoricalPullback.π₁ records (strictInclusion ι fixed) ⋙ evaluation) selector

/-- Lift the given comparison on actual completions through both pullbacks,
keeping the original H-record, strict completion, and the selector witness. -/
def givenCompletionSelectorRecordComparison (comparison : records₀ ≅ records₁) :
    givenCompletionSelectorDisplay ι fixed evaluation selector records₀ ⥤
      givenCompletionSelectorDisplay ι fixed evaluation selector records₁ :=
  let changeDisplay := changeGivenCompletionDisplay ι fixed comparison
  pullbackMap changeDisplay (𝟭 E) (𝟭 W)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro _ _ gamma
      change evaluation.map gamma.fst ≫ 𝟙 _ = 𝟙 _ ≫ evaluation.map gamma.fst
      rw [Category.comp_id, Category.id_comp])) (Iso.refl selector)

/-- The actual comparison inserts the original completion comparison in the
strict display's gluing, including the originally supplied identification. -/
theorem givenCompletionSelectorRecordComparison_gluing (comparison : records₀ ≅ records₁)
    (x : givenCompletionSelectorDisplay ι fixed evaluation selector records₀) :
    ((givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison).obj x).fst.iso =
      ((Functor.leftUnitor records₁ ≪≫ comparison.symm ≪≫ (Functor.rightUnitor records₀).symm).app
        x.fst.fst) ≪≫ (𝟭 (DiagramCompletion ι fixed)).mapIso x.fst.iso ≪≫
        ((Iso.refl (strictInclusion ι fixed)).app x.fst.snd).symm := rfl

/-- The original admitted record and witness are literally retained under the comparison. -/
theorem givenCompletionSelectorRecordComparison_record_witness (comparison : records₀ ≅ records₁)
    (x : givenCompletionSelectorDisplay ι fixed evaluation selector records₀) :
    let y := (givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison).obj x
    y.fst.fst = x.fst.fst ∧ y.snd = x.snd := ⟨rfl, rfl⟩

/-- The same comparison keeps both original arrow projections. -/
theorem givenCompletionSelectorRecordComparison_map (comparison : records₀ ≅ records₁)
    {x y : givenCompletionSelectorDisplay ι fixed evaluation selector records₀} (gamma : x ⟶ y) :
    let image := (givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison).map gamma
    image.fst.fst = gamma.fst.fst ∧ image.snd = gamma.snd := ⟨rfl, rfl⟩

/-- The completion comparison preserves the entire evaluation into the
original pullback, with identity on the original record and selector. -/
def givenCompletionSelectorRecordComparison_evaluation (comparison : records₀ ≅ records₁)
    (hinj : Function.Injective ι.obj) :
    givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison ⋙
        (givenCompletionSelectorStrictification ι fixed records₁ hinj evaluation selector).functor ≅
      (givenCompletionSelectorStrictification ι fixed records₀ hinj evaluation selector).functor :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp [givenCompletionSelectorRecordComparison, givenCompletionSelectorStrictification,
      nativeJointEvaluatedPresentation, pullbackMap])) (by
    intro x y gamma
    apply CategoricalPullback.hom_ext
    · change gamma.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ gamma.fst.fst
      rw [Category.comp_id, Category.id_comp]
    · change gamma.snd ≫ 𝟙 _ = 𝟙 _ ≫ gamma.snd
      rw [Category.comp_id, Category.id_comp])

/-- Restoring then applying the genuine completion comparison agrees with
restoring the other original completion, by the two actual counits. -/
def givenCompletionSelectorRecordComparison_restoration (comparison : records₀ ≅ records₁)
    (hinj : Function.Injective ι.obj) :
    (givenCompletionSelectorStrictification ι fixed records₀ hinj evaluation selector).inverse ⋙
        givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison ≅
      (givenCompletionSelectorStrictification ι fixed records₁ hinj evaluation selector).inverse :=
  let source := givenCompletionSelectorStrictification ι fixed records₀ hinj evaluation selector
  let target := givenCompletionSelectorStrictification ι fixed records₁ hinj evaluation selector
  let lift := givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison
  (target.fullyFaithfulFunctor.whiskeringRight _).preimageIso
    (Functor.associator source.inverse lift target.functor ≪≫
      Functor.isoWhiskerLeft source.inverse
        (givenCompletionSelectorRecordComparison_evaluation ι fixed evaluation selector comparison hinj) ≪≫
      source.counitIso ≪≫ target.counitIso.symm)

end SHIGURE.ConstrainedChanges
end

end

/-! # Shape and meaning cells on the actual evaluated strict completion -/

section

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

end

/-! # Pasting the actual displayed shape and meaning transitions -/

section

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

end
