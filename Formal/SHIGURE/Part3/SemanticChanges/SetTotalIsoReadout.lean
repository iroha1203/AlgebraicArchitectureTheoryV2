import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery

/-! # Classifying total model isomorphisms by theory and state isomorphisms

Apply the endpoint equivalence to the Part I model category and recover
both components of each total model isomorphism.
-/
universe u
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory

/-- All actual Part I total models have the same independent endpoint-isomorphism classification. -/
def totalModelEndpointIsoEquiv (X Y : TotalModel.{u}) :
    TotalEndpointIso setTheorySemantics X Y ≃ (X ≅ Y) :=
  totalEndpointIsoEquiv setTheorySemantics X Y

/-- The generic independent data are literally a theory iso and an actual model iso to its pullback. -/
def totalModelComponentDataEquiv (X Y : TotalModel.{u}) :
    (Σ e : X.base ≅ Y.base, X.fiber ≅ (Theory.modelPullback e.hom).obj Y.fiber) ≃
      TotalEndpointIso setTheorySemantics X Y where
  toFun d := ⟨d.1, d.2⟩
  invFun d := ⟨d.theoryIso, d.stateIso⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

/-- Independent actual theory and model isomorphisms classify all actual TotalModel isomorphisms. -/
def totalModelComponentIsoEquiv (X Y : TotalModel.{u}) :
    (Σ e : X.base ≅ Y.base, X.fiber ≅ (Theory.modelPullback e.hom).obj Y.fiber) ≃ (X ≅ Y) :=
  (totalModelComponentDataEquiv X Y).trans (totalModelEndpointIsoEquiv X Y)

/-- Reverse classification retains the whole recovered original theory and actual model comparison. -/
theorem totalModelComponentIsoEquiv_symm (X Y : TotalModel.{u}) (e : X ≅ Y) :
    (totalModelComponentIsoEquiv X Y).symm e =
      ⟨(TotalEndpointIso.ofIso e).theoryIso, (TotalEndpointIso.ofIso e).stateIso⟩ := rfl

/-- An actual total-model arrow is invertible exactly when both its original components are. -/
theorem totalModel_isIso_iff {X Y : TotalModel.{u}} (f : X ⟶ Y) :
    IsIso f ↔ IsIso (TotalModel.theory f) ∧ IsIso (TotalModel.state f) :=
  total_isIso_iff setTheorySemantics f

end SHIGURE.SemanticChanges
