import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficient

/-! # Exact original state maps under fixed polynomial scheme pullback -/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open SheafContextFamilies NativeSetFixedTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section

universe cb cbh co ch

variable {B : Type cb} {J : Type j} [Category.{cbh} B] [Category.{h} J]

/-- The state equation for an arbitrary existing coefficient family.

The CoGrothendieck map component formula proves the equality for every arrow
of the displayed total category, as recorded by `coefficientStateEquation_true`. -/
def coefficientStateEquation (F : CoefficientTheoryFamily.{cb,j,cbh,h,ch,co} B J)
    {R S : B} (b : R ⟶ S) {A C : TotalCategory (F.obj ⟨R⟩)} (H : A ⟶ C) : Prop :=
    ((Pseudofunctor.CoGrothendieck.map (F.map b.toLoc)).map H).fiber =
      (F.coefficientChange b A.base).map H.fiber ≫ (F.interchange b H.base).hom.app C.fiber

/-- The owning total map theorem reads the original state map for every
interpretation and all source and target models. -/
private theorem coefficientStateEquation_true (F : CoefficientTheoryFamily.{cb,j,cbh,h,ch,co} B J)
    {R S : B} (b : R ⟶ S) {A C : TotalCategory (F.obj ⟨R⟩)} (H : A ⟶ C) :
    coefficientStateEquation F b H :=
  Pseudofunctor.CoGrothendieck.map_map_fiber (F.map b.toLoc) H

end

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The whole underlying original arrow retained by the fixed coefficient functor. -/
theorem coefficientTotal_map_val (U : NamedContext D K) (f : Y ⟶ X)
    {data : SharedModels X K} {A B : FixedTotal D U data} (H : A ⟶ B) :
    ((coefficientTotal D U f data).map H).val = (totalCoefficientChange D U.ctx f).map H.val :=
  rfl

/-- The complete original map underlying every transported fixed map has the
state component given by its original scheme pullback followed by χ. -/
theorem coefficientTotal_state (U : NamedContext D K) (f : Y ⟶ X)
    {data : SharedModels X K} {A B : FixedTotal D U data} (H : A ⟶ B) :
    coefficientStateEquation (chosenCoefficientFamily D U.ctx) f.op H.val :=
  coefficientStateEquation_true (chosenCoefficientFamily D U.ctx) f.op H.val

end SHIGURE.PolynomialRealizations.FixedShared
