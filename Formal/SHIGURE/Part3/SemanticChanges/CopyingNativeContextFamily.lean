import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerve
import Formal.SHIGURE.Part3.SemanticChanges.CopyingNativeContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeRowsEquality
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativePointedBase

/-! The actual selected copying context family with common retained models. -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData

open DeclarationContext.Selected OriginalPartII

variable {J : Type j} [Category.{jh} J]
variable (D : TheoryPresentationData.{u,j,jh} (WithInitial J)) (S : Scheme.{u})

private def copyingContextAt (a : WithInitial J) : D.Ctxᵒᵖ ⥤ Cat where
  obj X := Cat.of (CopyingTheory.Models (theory (X.unop.val a)) S)
  map {_X _Y} h := (Copying.restrictCopyingPresentation (leOfHom h.unop a) S).toCatHom
  map_id _X := congrArg Functor.toCatHom (Copying.restrictCopyingPresentation_id _ S)
  map_comp f g := congrArg Functor.toCatHom
    (Copying.restrictCopyingPresentation_comp (leOfHom f.unop a) (leOfHom g.unop a) S).symm

private theorem copyingQuotientComp {E T W : Theory.{u}} (f : E ⟶ T) (g : T ⟶ W) :
    CopyingTheory.quotientPullback g S ⋙ CopyingTheory.quotientPullback f S =
      CopyingTheory.quotientPullback (f ≫ g) S :=
  Quotient.inductionOn₂ (motive := fun f g =>
    CopyingTheory.quotientPullback g S ⋙ CopyingTheory.quotientPullback f S =
      CopyingTheory.quotientPullback (f ≫ g) S) f g
    (fun i j => CopyingTheory.pullback_composition (B := S) i j)

/-- Strict restriction of declarations and original selected theory
pullback, on the actual locally split Law-model categories. -/
def copyingContextRows (S : Scheme.{u}) : TheoryRows D.Ctxᵒᵖ (WithInitial J)ᵒᵖ where
  coeff a := (copyingContextAt D S a.unop).toPseudoFunctor'
  pull X {_a _b} f := (CopyingTheory.quotientPullback ((D.restrictedTheoryFunctor X.unop).map f.unop) S).toCatHom
  pull_id X a := by
    let F := D.restrictedTheoryFunctor X.unop
    change (CopyingTheory.quotientPullback (F.map (𝟙 a.unop)) S).toCatHom = _
    rw [CategoryTheory.Functor.map_id]
    exact congrArg Functor.toCatHom (CopyingTheory.pullback_identity S)
  pull_comp X {_a _b _c} f g := by
    let F := D.restrictedTheoryFunctor X.unop
    change (CopyingTheory.quotientPullback (F.map (g.unop ≫ f.unop)) S).toCatHom = _
    rw [CategoryTheory.Functor.map_comp]
    exact congrArg Functor.toCatHom (copyingQuotientComp S (F.map g.unop) (F.map f.unop)).symm
  square {X Y} h {a b} f := by
    apply congrArg Functor.toCatHom
    let inside : Y.unop ≤ X.unop := leOfHom h.unop
    exact CopyingTheory.context_square (inside b.unop) (inside a.unop)
      (D.selectedRepresentative X.unop f.unop) (D.selectedRepresentative Y.unop f.unop)
      (fun _ => Subtype.ext rfl)
      (restrictedInterpretation_formula_inclusion (D.representative f.unop) (inside b.unop)
        (inside a.unop) (Y.unop.property.1 f.unop) (X.unop.property.1 f.unop))

theorem copyingContextRowsUnit (S : Scheme.{u}) (X : D.Ctxᵒᵖ) : (D.copyingContextRows S).UnitNatural X :=
  (D.copyingContextRows S).unitOfTransport X
    (fun a => ⟨(copyingContextAt D S a.unop).map_id X, rfl⟩)

theorem copyingContextRowsComp (S : Scheme.{u}) {X Y Z : D.Ctxᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (D.copyingContextRows S).CompNatural f g :=
  (D.copyingContextRows S).compOfTransport f g
    (fun a => ⟨(copyingContextAt D S a.unop).map_comp f g, rfl⟩)

private def fixedContextInclusions :
    (WithInitial.incl : J ⥤ WithInitial J).op ⟶ (Functor.const Jᵒᵖ).obj (Opposite.op WithInitial.star) where
  app a := (WithInitial.homTo a.unop).op
  naturality {x _y} _f := by
    apply Quiver.Hom.unop_inj
    exact @Subsingleton.elim
      (WithInitial.star ⟶ (WithInitial.incl : J ⥤ WithInitial J).obj x.unop) inferInstance _ _

abbrev copyingPointedContextFamily :=
  (pointedReference (D.copyingContextRows S) (Opposite.op WithInitial.star)).family
    (WithInitial.incl : J ⥤ WithInitial J).op fixedContextInclusions
    (pointedRowsUnit (D.copyingContextRows S) (Opposite.op WithInitial.star) (D.copyingContextRowsUnit S))
    (pointedRowsComp (D.copyingContextRows S) (Opposite.op WithInitial.star) (fun f g => D.copyingContextRowsComp S f g))

variable (injective : ∀ a : J, Function.Injective (D.representative (WithInitial.homTo a)).onSort)

theorem copyingPointedContextNativeRows
    (a : PointedBase (D.copyingContextRows S) (Opposite.op WithInitial.star)) :
    ReferenceSection.nativeRows (WithInitial.incl : J ⥤ WithInitial J).op fixedContextInclusions (pointedRows (D.copyingContextRows S) (Opposite.op WithInitial.star)) a =
      (D.copyingContextInclusions injective
        (PointedBase.point (D.copyingContextRows S) (Opposite.op WithInitial.star) a).base.unop).nativePullbacks S := by
  apply NativeTheoryPullbacks.ext_data
  · rfl
  · intro x y f
    apply heq_of_eq
    let X := (PointedBase.point (D.copyingContextRows S) (Opposite.op WithInitial.star) a).base.unop
    let q := (D.restrictedTheoryFunctor X).map ((WithInitial.incl : J ⥤ WithInitial J).map f)
    change CopyingTheory.quotientPullback q S = CopyingTheory.pullback q.out S
    exact (congrArg (fun p => CopyingTheory.quotientPullback p S) (Quotient.out_eq q)).symm
  · intro x
    rfl

def copyingPointedContextMode (a : PointedBase (D.copyingContextRows S) (Opposite.op WithInitial.star)) :
    PrimitiveTheoryMode.{j,jh,u + 1,u + 1} ((D.copyingPointedContextFamily S).obj (.mk a)) := by
  let M := (PointedBase.point (D.copyingContextRows S) (Opposite.op WithInitial.star) a).fiber
  exact cast (congrArg (fun E : NativeTheoryPullbacks.{j,jh,u + 1,u + 1,u + 1,u + 1} J
      (CopyingTheory.Models (theory ((PointedBase.point (D.copyingContextRows S) (Opposite.op WithInitial.star) a).base.unop.val WithInitial.star)) S) => PrimitiveTheoryMode (E.semantics M))
    (D.copyingPointedContextNativeRows S injective a).symm)
    ((D.copyingContextInclusions injective
      (PointedBase.point (D.copyingContextRows S) (Opposite.op WithInitial.star) a).base.unop).mode S M)

/-- Pseudonatural readout of the original equations on supported contexts. -/
def copyingPointedContextEvaluation :=
  (D.copyingPointedContextFamily S).primitiveEvaluation (D.copyingPointedContextMode S injective)

/-- The total nerve uses the same referenced family as primitive evaluation. -/
abbrev copyingPointedContextNerve (n : ℕ) := nerveFamily (D.copyingPointedContextFamily S).totalFamily n

/-- The Segal equivalences form one pseudonatural transformation over the
same pointed family, with all face and degeneracy maps inherited from it. -/
theorem copyingPointedContextSegal (n : ℕ) (hn : 2 ≤ n) :
    let P := (D.copyingPointedContextFamily S).totalFamily
    ∃ e : nerveFamily P n ⟶ gluedFamily P n,
      (∀ b, ((e.app (.mk b)).toFunctor).IsEquivalence) ∧
      (∀ b, Nonempty ((e.app (.mk b)).toFunctor ⋙ gluedTarget (P.obj (.mk b)) n ≅
        nerveLast (P.obj (.mk b)) n)) :=
  changeNerve_segal_pseudonatural (D.copyingPointedContextFamily S).totalFamily n hn

end SHIGURE.SemanticChanges.TheoryPresentationData
