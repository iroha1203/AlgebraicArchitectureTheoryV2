import Formal.SHIGURE.Part3.SemanticChanges.NativeSetTotalConsumers

/-! # The whole fixed state Hom in the actual Part I total category

The state arrow of a literal change may be noninvertible. The actual total
arrows over the original quotient interpretation, fixing the original
designated carriers, recover all fixed-model state arrows.
-/

universe u

noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetTotalConsumers

open CategoryTheory
open LiteralMixed

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Interpret every whole original fixed state Hom over its exact quotient theory arrow. -/
def literalFixedStateTotal (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    TotalModel.ofModel P.theory A.model ⟶ TotalModel.ofModel Q.theory B.model :=
  TotalModel.homMk (ClosedFixedTheory.Hom.theoryHom f) (FixedModel.Hom.modelHom g)

/-- Decode the original state of an actual total arrow at the specified quotient theory arrow. -/
def literalTotalStateAt (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (h : TotalModel.ofModel P.theory A.model ⟶ TotalModel.ofModel Q.theory B.model)
    (over : h.base = ClosedFixedTheory.Hom.theoryHom f) :
    A.model ⟶ ((ClosedFixedTheory.pullback D f).obj B).model :=
  TotalModel.state h ≫ eqToHom
    (congrArg (fun v => (Theory.modelPullback v).obj B.model) over)

/-- The actual total state lies over the prescribed theory map and has the original fixed-sort identities. -/
def IsLiteralFixedState (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (h : TotalModel.ofModel P.theory A.model ⟶ TotalModel.ofModel Q.theory B.model) : Prop :=
  ∃ over : h.base = ClosedFixedTheory.Hom.theoryHom f,
    FixedModel.FixesCarriers A ((ClosedFixedTheory.pullback D f).obj B)
      (literalTotalStateAt f D A B h over)

/-- For Theorem 7.6, decoding an inserted fixed map over its prescribed theory arrow removes only
identity transport. -/
private theorem literalTotalStateAt_fixedState (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) (over) :
    literalTotalStateAt f D A B (literalFixedStateTotal f D A B g) over =
      FixedModel.Hom.modelHom g := by
  change FixedModel.Hom.modelHom g ≫ eqToHom _ = _
  exact Category.comp_id _

/-- The prescribed base arrow and shared-carrier identities let Theorem 7.6 reconstruct the entire
total arrow from its decoded state. -/
private theorem literalFixedStateTotal_recover (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (h : TotalModel.ofModel P.theory A.model ⟶ TotalModel.ofModel Q.theory B.model)
    (over : h.base = ClosedFixedTheory.Hom.theoryHom f)
    (fixed : FixedModel.FixesCarriers A ((ClosedFixedTheory.pullback D f).obj B)
      (literalTotalStateAt f D A B h over)) :
    literalFixedStateTotal f D A B (FixedModel.Hom.mk (literalTotalStateAt f D A B h over) fixed) = h := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ over.symm
  rfl

/-- The complete actual fixed state Hom is exactly the actual total states
over its original quotient with the original prescribed carrier identities. -/
def literalTotalStateHomEquiv (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) :
    FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B) ≃
      {h : TotalModel.ofModel P.theory A.model ⟶ TotalModel.ofModel Q.theory B.model //
        IsLiteralFixedState f D A B h} where
  toFun g := ⟨literalFixedStateTotal f D A B g, ⟨rfl, by
    rw [literalTotalStateAt_fixedState]
    exact FixedModel.Hom.fixes g⟩⟩
  invFun h := FixedModel.Hom.mk (literalTotalStateAt f D A B h.val h.property.choose)
    h.property.choose_spec
  left_inv g := FixedModel.Hom.ext (literalTotalStateAt_fixedState f D A B g rfl)
  right_inv h := Subtype.ext (literalFixedStateTotal_recover f D A B h.val
    h.property.choose h.property.choose_spec)

/-- Evaluating a whole original fixed Hom through the literal strict fiber
gives exactly the same actual total state arrow. -/
theorem literalFiberTotal_comparison (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    (literalFiberTotal f D A B ((strictEndpointHomEquiv f D A B).symm g)).comparison =
      literalFixedStateTotal f D A B g := by
  unfold literalFiberTotal
  rw [strictEndpointHomEquiv_right_inverse]
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (representative_eq f)
  change (PrimitiveModelMap.ofModelHom (representativeModelHom f D A B g)).toModelHom = _
  rw [PrimitiveModelMap.toModelHom_ofModelHom]
  rfl

end SHIGURE.SemanticChanges.NativeSetTotalConsumers
