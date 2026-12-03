import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerve
import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorNativeContextTransport
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeRowsEquality
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativePointedBase

/-! The actual selected tensor context family with a common retained model. -/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal

open OriginalPartII

variable {k : Type u} [CommRing k] {J : Type j} [Category.{jh} J]
variable (D : Specified.ChosenTheoryDiagram (k := k) (WithInitial J))
variable (R : CommAlgCat.{u} k)

private def tensorContextAt (a : WithInitial J) : D.Contextsᵒᵖ ⥤ Cat where
  obj X := Cat.of (Specified.Models (X.unop.selected a).selected R)
  map {_X _Y} h := (Specified.Context.models (leOfHom h.unop a) R).toCatHom
  map_id X := by
    apply congrArg Functor.toCatHom
    change Specified.nativeQuotientPullback (Specified.Context.between
      (le_rfl : X.unop.selected a ≤ X.unop.selected a)).arrow R = _
    rw [Specified.Context.between_id, Specified.nativeQuotientPullback_id]
    rfl
  map_comp {_X _Y _Z} f g := by
    apply congrArg Functor.toCatHom
    change Specified.nativeQuotientPullback (Specified.Context.between
      (leOfHom (f ≫ g).unop a)).arrow R = _
    rw [← Specified.Context.between_comp (leOfHom g.unop a) (leOfHom f.unop a)]
    exact (Specified.nativeQuotientPullback_comp _ _ R).symm

/-- The strict context maps and genuine selected theory maps on the same
underlying Law-model categories. -/
def tensorContextRows (R : CommAlgCat.{u} k) : TheoryRows D.Contextsᵒᵖ (WithInitial J)ᵒᵖ where
  coeff a := (tensorContextAt D R a.unop).toPseudoFunctor'
  pull X {_a _b} f := (Specified.nativeQuotientPullback
    ((D.selectedTheory X.unop).map f.unop) R).toCatHom
  pull_id X a := by
    let F := D.selectedTheory X.unop
    change (Specified.nativeQuotientPullback (F.map (𝟙 a.unop)) R).toCatHom = _
    rw [CategoryTheory.Functor.map_id]
    exact congrArg Functor.toCatHom (Specified.nativeQuotientPullback_id _ R)
  pull_comp X {_a _b _c} f g := by
    let F := D.selectedTheory X.unop
    change (Specified.nativeQuotientPullback (F.map (g.unop ≫ f.unop)) R).toCatHom = _
    rw [CategoryTheory.Functor.map_comp]
    exact congrArg Functor.toCatHom (Specified.nativeQuotientPullback_comp (F.map g.unop) (F.map f.unop) R).symm
  square {_X _Y} h {_a _b} f :=
    congrArg Functor.toCatHom (D.model_square (leOfHom h.unop) R f.unop)

theorem tensorContextRowsUnit (R : CommAlgCat.{u} k) (X : D.Contextsᵒᵖ) : (tensorContextRows D R).UnitNatural X :=
  (tensorContextRows D R).unitOfTransport X
    (fun a => ⟨(tensorContextAt D R a.unop).map_id X, rfl⟩)

theorem tensorContextRowsComp (R : CommAlgCat.{u} k) {X Y Z : D.Contextsᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorContextRows D R).CompNatural f g :=
  (tensorContextRows D R).compOfTransport f g
    (fun a => ⟨(tensorContextAt D R a.unop).map_comp f g, rfl⟩)

private def fixedContextInclusions :
    (WithInitial.incl : J ⥤ WithInitial J).op ⟶ (Functor.const Jᵒᵖ).obj (Opposite.op WithInitial.star) where
  app a := (WithInitial.homTo a.unop).op
  naturality {x _y} _f := by
    apply Quiver.Hom.unop_inj
    exact @Subsingleton.elim
      (WithInitial.star ⟶ (WithInitial.incl : J ⥤ WithInitial J).obj x.unop) inferInstance _ _

/-- All supported selected contexts with their actual retained models.
A context restriction sends the fixed model to the literal named reduct. -/
abbrev tensorPointedContextFamily :=
  (pointedReference (tensorContextRows D R) (Opposite.op WithInitial.star)).family
    (WithInitial.incl : J ⥤ WithInitial J).op fixedContextInclusions
    (pointedRowsUnit (tensorContextRows D R) (Opposite.op WithInitial.star) (tensorContextRowsUnit D R))
    (pointedRowsComp (tensorContextRows D R) (Opposite.op WithInitial.star) (fun f g => tensorContextRowsComp D R f g))

variable (injective : ∀ a : J, Function.Injective (D.rep (WithInitial.homTo a)).program.onSort)

/-- The selected row, after changing from quotients to representatives, is
the native comparison mode already used for the six equations. -/
theorem tensorPointedContextNativeRows
    (a : PointedBase (tensorContextRows D R) (Opposite.op WithInitial.star)) :
    ReferenceSection.nativeRows (WithInitial.incl : J ⥤ WithInitial J).op fixedContextInclusions (pointedRows (tensorContextRows D R) (Opposite.op WithInitial.star)) a =
      (tensorContextInclusions D injective (PointedBase.point (tensorContextRows D R) (Opposite.op WithInitial.star) a).base.unop).nativePullbacks R := by
  apply NativeTheoryPullbacks.ext_data
  · rfl
  · intro x y f
    apply heq_of_eq
    let X := (PointedBase.point (tensorContextRows D R) (Opposite.op WithInitial.star) a).base.unop
    let q := (D.selectedTheory X).map ((WithInitial.incl : J ⥤ WithInitial J).map f)
    change Specified.nativeQuotientPullback q R = Specified.pullback q.out R
    exact (Specified.nativeQuotientPullback_out q R).symm
  · intro x
    rfl

def tensorPointedContextMode (a : PointedBase (tensorContextRows D R) (Opposite.op WithInitial.star)) :
    PrimitiveTheoryMode.{j,jh,u + 1,u} ((tensorPointedContextFamily D R).obj (.mk a)) := by
  let M := (PointedBase.point (tensorContextRows D R) (Opposite.op WithInitial.star) a).fiber
  exact cast (congrArg (fun E : NativeTheoryPullbacks.{j,jh,u + 1,u,u + 1,u} J
      (Specified.Models ((PointedBase.point (tensorContextRows D R) (Opposite.op WithInitial.star) a).base.unop.selected WithInitial.star).selected R) => PrimitiveTheoryMode (E.semantics M))
    (tensorPointedContextNativeRows D R injective a).symm)
    ((tensorContextInclusions D injective (PointedBase.point (tensorContextRows D R) (Opposite.op WithInitial.star) a).base.unop).mode R M)

/-- Pseudonatural readout on all supported selected contexts. -/
def tensorPointedContextEvaluation :=
  (tensorPointedContextFamily D R).primitiveEvaluation (tensorPointedContextMode D R injective)

/-- The total nerve uses the same referenced family as primitive evaluation. -/
abbrev tensorPointedContextNerve (n : ℕ) := nerveFamily (tensorPointedContextFamily D R).totalFamily n

/-- The Segal equivalences form one pseudonatural transformation over the
same pointed family, with all face and degeneracy maps inherited from it. -/
theorem tensorPointedContextSegal (n : ℕ) (hn : 2 ≤ n) :
    let P := (tensorPointedContextFamily D R).totalFamily
    ∃ e : nerveFamily P n ⟶ gluedFamily P n,
      (∀ b, ((e.app (.mk b)).toFunctor).IsEquivalence) ∧
      (∀ b, Nonempty ((e.app (.mk b)).toFunctor ⋙ gluedTarget (P.obj (.mk b)) n ≅
        nerveLast (P.obj (.mk b)) n)) :=
  changeNerve_segal_pseudonatural (tensorPointedContextFamily D R).totalFamily n hn

end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal
