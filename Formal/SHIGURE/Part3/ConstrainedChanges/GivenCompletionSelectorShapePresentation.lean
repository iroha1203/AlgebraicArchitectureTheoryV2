import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionPresentationResponse

/-! # Shape and meaning transport of the same original selector -/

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
