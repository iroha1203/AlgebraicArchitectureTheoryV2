import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeQuotientReadout
import Mathlib.CategoryTheory.Whiskering

/-! # Original endpoints of all primitive comparisons

Theorem 7.6 endpoint APIs read the original theories and models directly.
The source and target functors are defined on those original endpoint objects
and the actual endpoint isomorphisms, and commute with the explicit equivalence.
The inverse endpoint comparison is precisely the counit equality transport.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- Source functor on original primitive data, using its actual source comparison. -/
def primitiveTotalComparisonSource :
    PrimitiveTotalComparisonGroupoid.{u} ⥤ Core TotalModel.{u} where
  obj X := ⟨X.sourceTotal⟩
  map f := ⟨Comma.leftIso f.hom.iso⟩
  map_id X := by apply Core.hom_ext; rfl
  map_comp f g := by apply Core.hom_ext; rfl

/-- Target functor on original primitive data, using its actual target comparison. -/
def primitiveTotalComparisonTarget :
    PrimitiveTotalComparisonGroupoid.{u} ⥤ Core TotalModel.{u} where
  obj X := ⟨X.targetTotal⟩
  map f := ⟨Comma.rightIso f.hom.iso⟩
  map_id X := by apply Core.hom_ext; rfl
  map_comp f g := by apply Core.hom_ext; rfl

/-- The direct original source functor commutes with actual change evaluation. -/
theorem primitiveTotalComparisonFunctor_source :
    primitiveTotalComparisonFunctor ⋙ source TotalModel.{u} =
      primitiveTotalComparisonSource := rfl

/-- The direct original target functor commutes with actual change evaluation. -/
theorem primitiveTotalComparisonFunctor_target :
    primitiveTotalComparisonFunctor ⋙ target TotalModel.{u} =
      primitiveTotalComparisonTarget := rfl

/-- The original source endpoint is retained as a complete theory/model pair. -/
@[simp] theorem primitiveTotalComparisonSource_obj (X : PrimitiveTotalComparisonGroupoid.{u}) :
    primitiveTotalComparisonSource.obj X = ⟨X.sourceTotal⟩ := rfl

/-- The independently given target is retained as a complete theory/model pair. -/
@[simp] theorem primitiveTotalComparisonTarget_obj (X : PrimitiveTotalComparisonGroupoid.{u}) :
    primitiveTotalComparisonTarget.obj X = ⟨X.targetTotal⟩ := rfl

/-- The entire source endpoint isomorphism is the independent raw source input. -/
theorem primitiveTotalComparisonSource_map_iso
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    (primitiveTotalComparisonSource.map c.toHom).iso =
      (⟨c.val.1, c.val.2.2.1⟩ : TotalEndpointIso setTheorySemantics
        X.sourceTotal Y.sourceTotal).toIso := by
  apply Iso.ext
  rfl

/-- The entire target endpoint isomorphism is the independent raw target input. -/
theorem primitiveTotalComparisonTarget_map_iso
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    (primitiveTotalComparisonTarget.map c.toHom).iso =
      (⟨c.val.2.1, c.val.2.2.2⟩ : TotalEndpointIso setTheorySemantics
        X.targetTotal Y.targetTotal).toIso := by
  apply Iso.ext
  rfl

/-- The source functor reads exactly the original theory hom of every raw input. -/
theorem primitiveTotalComparisonSource_map_theory
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    (primitiveTotalComparisonSource.map c.toHom).iso.hom.base = c.val.1.hom := rfl

/-- The target functor reads exactly the independent other original theory hom. -/
theorem primitiveTotalComparisonTarget_map_theory
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    (primitiveTotalComparisonTarget.map c.toHom).iso.hom.base = c.val.2.1.hom := rfl

/-- The source functor keeps the original complete model-map hom. -/
theorem primitiveTotalComparisonSource_map_state
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    TotalModel.state (primitiveTotalComparisonSource.map c.toHom).iso.hom =
      c.val.2.2.1.hom := rfl

/-- The target functor keeps the independent complete target model-map hom. -/
theorem primitiveTotalComparisonTarget_map_state
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    TotalModel.state (primitiveTotalComparisonTarget.map c.toHom).iso.hom =
      c.val.2.2.2.hom := rfl

/-- Every original source state value is retained at every original sort and element. -/
theorem primitiveTotalComparisonSource_map_apply
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y)
    (s : X.sourceTheory.signature.SortType) (x : X.sourceModel.obj.carrier s) :
    (TotalModel.state (primitiveTotalComparisonSource.map c.toHom).iso.hom).hom.onSort s x =
      c.val.2.2.1.hom.hom.onSort s x := rfl

/-- Every original target state value is retained at every original sort and element. -/
theorem primitiveTotalComparisonTarget_map_apply
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y)
    (s : X.targetTheory.signature.SortType) (x : X.targetModel.obj.carrier s) :
    (TotalModel.state (primitiveTotalComparisonTarget.map c.toHom).iso.hom).hom.onSort s x =
      c.val.2.2.2.hom.hom.onSort s x := rfl

/-- Inverse evaluation reads the actual source theory literally. -/
@[simp] theorem primitiveTotalComparisonInverse_sourceTheory (Y : ChangeGroupoid TotalModel.{u}) :
    (primitiveTotalComparisonInverse.obj Y).sourceTheory = Y.of.left.base := rfl

/-- Inverse evaluation reads the actual target theory literally. -/
@[simp] theorem primitiveTotalComparisonInverse_targetTheory (Y : ChangeGroupoid TotalModel.{u}) :
    (primitiveTotalComparisonInverse.obj Y).targetTheory = Y.of.right.base := rfl

/-- Inverse evaluation reads the actual source model literally in its original fiber. -/
@[simp] theorem primitiveTotalComparisonInverse_sourceModel (Y : ChangeGroupoid TotalModel.{u}) :
    (primitiveTotalComparisonInverse.obj Y).sourceModel = Y.of.left.fiber := rfl

/-- Inverse evaluation reads the actual target model literally in its original fiber. -/
@[simp] theorem primitiveTotalComparisonInverse_targetModel (Y : ChangeGroupoid TotalModel.{u}) :
    (primitiveTotalComparisonInverse.obj Y).targetModel = Y.of.right.fiber := rfl

/-- Inverse evaluation reads back the whole original actual change hom. -/
@[simp] theorem primitiveTotalComparisonInverse_comparison (Y : ChangeGroupoid TotalModel.{u}) :
    (primitiveTotalComparisonInverse.obj Y).comparison = Y.of.hom :=
  PrimitiveChangeObject.ofArrow_comparison Y.of

/-- All original state values survive inverse evaluation, including the sort-carrier
transport determined by the recovered whole quotient theory map. -/
theorem primitiveTotalComparisonInverse_comparison_apply
    (Y : ChangeGroupoid TotalModel.{u}) (s : Y.of.left.base.signature.SortType)
    (x : Y.of.left.fiber.obj.carrier s) :
    (TotalModel.state (primitiveTotalComparisonInverse.obj Y).comparison).hom.onSort s x =
      cast (congrArg
        (fun k : Y.of.left.base ⟶ Y.of.right.base =>
          ((Theory.modelPullback k).obj Y.of.right.fiber).obj.carrier s)
        (PrimitiveChangeQuotient.ofTotalHom_theory Y.of.hom).symm)
        ((TotalModel.state Y.of.hom).hom.onSort s x) :=
  PrimitiveChangeQuotient.ofTotalHom_apply Y.of.hom s x

/-- The inverse's original source endpoint is naturally the actual original source. -/
def primitiveTotalComparisonInverseSourceIso :
    primitiveTotalComparisonInverse ⋙ primitiveTotalComparisonSource ≅ source TotalModel.{u} :=
  Functor.isoWhiskerRight primitiveTotalComparisonCounitIso (source TotalModel)

/-- The inverse's original target endpoint is naturally the actual original target. -/
def primitiveTotalComparisonInverseTargetIso :
    primitiveTotalComparisonInverse ⋙ primitiveTotalComparisonTarget ≅ target TotalModel.{u} :=
  Functor.isoWhiskerRight primitiveTotalComparisonCounitIso (target TotalModel)

/-- The inverse source comparison is the source endpoint of the actual counit square. -/
theorem primitiveTotalComparisonInverseSourceIso_app_iso (Y : ChangeGroupoid TotalModel.{u}) :
    (primitiveTotalComparisonInverseSourceIso.hom.app Y).iso =
      Comma.leftIso (primitiveTotalComparisonCounitComponent Y).hom.iso := rfl

/-- The inverse target comparison is the target endpoint of the actual counit square. -/
theorem primitiveTotalComparisonInverseTargetIso_app_iso (Y : ChangeGroupoid TotalModel.{u}) :
    (primitiveTotalComparisonInverseTargetIso.hom.app Y).iso =
      Comma.rightIso (primitiveTotalComparisonCounitComponent Y).hom.iso := rfl

/-- The source comparison is exactly equality transport of the original actual endpoint. -/
theorem primitiveTotalComparisonInverseSourceIso_app_eqToIso
    (Y : ChangeGroupoid TotalModel.{u}) :
    primitiveTotalComparisonInverseSourceIso.app Y =
      eqToIso (congrArg (source TotalModel).obj (primitiveTotalComparison_object_counit Y)) := by
  change (source TotalModel).mapIso (eqToIso (primitiveTotalComparison_object_counit Y)) = _
  exact eqToIso_map _ _

/-- The target comparison is exactly equality transport of the original actual endpoint. -/
theorem primitiveTotalComparisonInverseTargetIso_app_eqToIso
    (Y : ChangeGroupoid TotalModel.{u}) :
    primitiveTotalComparisonInverseTargetIso.app Y =
      eqToIso (congrArg (target TotalModel).obj (primitiveTotalComparison_object_counit Y)) := by
  change (target TotalModel).mapIso (eqToIso (primitiveTotalComparison_object_counit Y)) = _
  exact eqToIso_map _ _

end SHIGURE.SemanticChanges
