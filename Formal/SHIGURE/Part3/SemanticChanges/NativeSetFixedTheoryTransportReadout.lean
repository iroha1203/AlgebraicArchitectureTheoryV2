import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContextState
import Mathlib.CategoryTheory.Whiskering

/-! # Original carrier readouts and coefficient action on fixed theory changes -/

universe u j h b bh

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory Opposite SetTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open LiteralMixed

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)

/-- The actual quotient-valued state on every original carrier is the completed raw map. -/
theorem arrow_point (X : RawChange I D)
    (s : (I.obj X.1).theory.signature.SortType)
    (x : (arrow I D X).left.fiber.model.obj.carrier s) :
    cast (ClosedFixedTheory.pullbackObj_carrier D (I.map X.2.2.1) (arrow I D X).right.fiber s)
      ((FixedModel.Hom.modelHom (arrow I D X).hom.fiber).hom.onSort s x) =
      completeMaps (I.map X.2.2.1) D X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2.val s x :=
  fixedHomEquiv_apply (I.map X.2.2.1) D X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 s x

/-- The actual Set coefficient family on the whole row of original fixed model categories. -/
def coefficientFamily (B : Type b) [Category.{bh} B] : CoefficientTheoryFamily B J :=
  constantCoefficientFamily B (semantics I D)

/-- Its actual total coefficient transport for every original coefficient arrow. -/
def coefficientTotal (B : Type b) [Category.{bh} B] {R R' : B} (v : R ⟶ R') :
    TotalCategory (semantics I D) ⥤ TotalCategory (semantics I D) :=
  Pseudofunctor.CoGrothendieck.map ((coefficientFamily I D B).map v.toLoc)

/-- In Set the full fixed theory coefficient transport is identity, including every noninvertible state. -/
theorem coefficientTotal_eq (B : Type b) [Category.{bh} B] {R R' : B} (v : R ⟶ R') :
    coefficientTotal I D B v = 𝟭 (TotalCategory (semantics I D)) :=
  Pseudofunctor.CoGrothendieck.map_id_eq _

/-- The raw variable families are retained by coefficient transport on the whole actual change groupoid. -/
def rawCoefficientEvaluationIso (B : Type b) [Category.{bh} B] {R R' : B} (v : R ⟶ R') :
    rawEvaluation I D ⋙ mapChanges (coefficientTotal I D B v) ≅ rawEvaluation I D :=
  Functor.isoWhiskerLeft _ (mapChangesIso (eqToIso (coefficientTotal_eq I D B v)) ≪≫ mapChangesId _) ≪≫
    Functor.rightUnitor _

namespace Retained

variable {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside)

/-- Compute postcomposition by equality of fixed models as a carrier cast to read the retained state
in Theorem 7.6. -/
private theorem fixedCompEqToHom_apply {P : ClosedFixedTheory K} {A B C : P.fixedModels D}
    (f : A ⟶ B) (same : B = C) (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    (FixedModel.Hom.modelHom (f ≫ eqToHom same)).hom.onSort s x =
      cast (congrArg (fun M : P.fixedModels D => M.model.obj.carrier s) same)
        ((FixedModel.Hom.modelHom f).hom.onSort s x) := by
  rw [FixedModel.Hom.modelHom_comp, Model.comp_apply, ClosedFixedTheory.eqToHom_apply]

/-- Every retained state value is the original value at the same retained
declaration, with precisely the carrier transport of the actual χ. -/
theorem contextTotal_state_apply {A B : TotalCategory (semantics R.large D)} (g : A ⟶ B)
    (s : (R.small.obj A.base).theory.signature.SortType)
    (x : A.fiber.model.obj.carrier ((DeclarationContext.Selected.namesOfLE (inside A.base)).onSort s)) :
    (FixedModel.Hom.modelHom ((R.contextTotal D).map g).fiber).hom.onSort s x =
      cast (congrArg (fun M : (R.small.obj A.base).fixedModels D => M.model.obj.carrier s)
        (Functor.congr_obj (R.pullback_square D g.base) B.fiber))
        ((FixedModel.Hom.modelHom g.fiber).hom.onSort
          ((DeclarationContext.Selected.namesOfLE (inside A.base)).onSort s) x) := by
  rw [eq_of_heq (R.contextTotal_state D g)]
  let χ := Functor.congr_obj (R.pullback_square D g.base) B.fiber
  change (FixedModel.Hom.modelHom ((R.atIndex D A.base).map g.fiber ≫ eqToHom χ)).hom.onSort s x = _
  exact fixedCompEqToHom_apply D ((R.atIndex D A.base).map g.fiber) χ s x

/-- Context and coefficient transports commute as actual total functors on all original fixed states and comparisons. -/
theorem coefficient_context_total (B : Type b) [Category.{bh} B] {Q Q' : B} (v : Q ⟶ Q') :
    R.contextTotal D ⋙ coefficientTotal R.small D B v =
      coefficientTotal R.large D B v ⋙ R.contextTotal D := by
  simp only [coefficientTotal_eq, Functor.comp_id, Functor.id_comp]

end Retained
end SHIGURE.SemanticChanges.NativeSetFixedTheory
