import Formal.SHIGURE.Part3.SemanticChanges.SetTotalComparisonData
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # Every actual total-model comparison from literal independent components

The input is the literal Σ of original theory and original model isomorphisms,
with the two explicit quotient-theory and actual-model equations. The generic
classification recovers every Arrow isomorphism and every change-groupoid map.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- The actual comparison problem retains independent Σ data and both original equations. -/
def SetTotalComparison {X₀ X₁ Y₀ Y₁ : TotalModel.{u}} (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :=
  {d : SetTotalComparisonData X₀ X₁ Y₀ Y₁ //
    ∃ q : d.TheorySquare h h', d.StateSquare h h' q}

namespace SetTotalComparison

variable {X₀ X₁ Y₀ Y₁ : TotalModel.{u}} {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁}

/-- Reinterpret the complete actual Σ input as the generic comparison data. -/
def toRaw (c : SetTotalComparison h h') : TotalComparison setTheorySemantics h h' := by
  refine ⟨SetTotalComparisonData.toRaw c.val, ?_⟩
  rcases c.property with ⟨q, hq⟩
  exact ⟨q, (SetTotalComparisonData.stateSquare_iff c.val h h' q).1 hq⟩

/-- Recover the entire original actual Σ and its two model equations. -/
def ofRaw (c : TotalComparison setTheorySemantics h h') : SetTotalComparison h h' := by
  refine ⟨SetTotalComparisonData.ofRaw c.val, ?_⟩
  have hs : (SetTotalComparisonData.ofRaw c.val).toRaw.Square h h' := by
    rw [SetTotalComparisonData.toRaw_ofRaw]
    exact c.property
  rcases hs with ⟨q, hq⟩
  exact ⟨q, (SetTotalComparisonData.stateSquare_iff _ h h' q).2 hq⟩

/-- The full independent actual input is recovered, including both state isomorphisms. -/
theorem ofRaw_toRaw (c : SetTotalComparison h h') : ofRaw (toRaw c) = c := by
  apply Subtype.ext
  exact SetTotalComparisonData.ofRaw_toRaw c.val

/-- Every generic actual comparison is recovered without changing either endpoint datum. -/
theorem toRaw_ofRaw (c : TotalComparison setTheorySemantics h h') : toRaw (ofRaw c) = c := by
  apply Subtype.ext
  exact SetTotalComparisonData.toRaw_ofRaw c.val

/-- The two comparison inputs agree on their whole independent data and both equations. -/
def equivRaw (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    SetTotalComparison h h' ≃ TotalComparison setTheorySemantics h h' where
  toFun := toRaw
  invFun := ofRaw
  left_inv := ofRaw_toRaw
  right_inv := toRaw_ofRaw

end SetTotalComparison

variable {X₀ X₁ Y₀ Y₁ : TotalModel.{u}}

/-- Theorem 7.6 for all actual models: the literal independent components classify all Arrow isomorphisms. -/
def setTotalComparisonArrowIsoEquiv (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    SetTotalComparison h h' ≃ (Arrow.mk h ≅ Arrow.mk h') :=
  (SetTotalComparison.equivRaw h h').trans
    (totalComparisonArrowIsoEquiv setTheorySemantics h h')

/-- The same actual components classify every morphism of the full change groupoid. -/
def setTotalComparisonChangeHomEquiv (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    SetTotalComparison h h' ≃ (change TotalModel h ⟶ change TotalModel h') :=
  (SetTotalComparison.equivRaw h h').trans
    (totalComparisonChangeHomEquiv setTheorySemantics h h')

/-- The original source theory hom remains the source component of the actual comparison. -/
theorem setTotalComparisonArrowIsoEquiv_sourceTheory (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (c : SetTotalComparison h h') :
    ((setTotalComparisonArrowIsoEquiv h h') c).hom.left.base = c.val.1.hom := rfl

/-- The original target theory hom remains the target component of the actual comparison. -/
theorem setTotalComparisonArrowIsoEquiv_targetTheory (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (c : SetTotalComparison h h') :
    ((setTotalComparisonArrowIsoEquiv h h') c).hom.right.base = c.val.2.1.hom := rfl

/-- The source state is the entire original model-map hom from the independent Σ. -/
theorem setTotalComparisonArrowIsoEquiv_sourceState (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (c : SetTotalComparison h h') :
    TotalModel.state (((setTotalComparisonArrowIsoEquiv h h') c).hom.left) = c.val.2.2.1.hom := rfl

/-- The target state is the entire other original model-map hom from the independent Σ. -/
theorem setTotalComparisonArrowIsoEquiv_targetState (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (c : SetTotalComparison h h') :
    TotalModel.state (((setTotalComparisonArrowIsoEquiv h h') c).hom.right) = c.val.2.2.2.hom := rfl

/-- Reverse extraction retains the full four independent component isomorphisms. -/
theorem setTotalComparisonArrowIsoEquiv_symm_data (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (e : Arrow.mk h ≅ Arrow.mk h') :
    ((setTotalComparisonArrowIsoEquiv h h').symm e).val =
      SetTotalComparisonData.ofRaw (TotalComparison.ofArrowIso e).val := rfl

/-- Every actual independent comparison input survives both directions unchanged. -/
theorem setTotalComparisonArrowIsoEquiv_symm_apply_apply (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (c : SetTotalComparison h h') :
    (setTotalComparisonArrowIsoEquiv h h').symm ((setTotalComparisonArrowIsoEquiv h h') c) = c :=
  (setTotalComparisonArrowIsoEquiv h h').symm_apply_apply c

/-- Every actual Arrow isomorphism is recovered as a whole isomorphism. -/
theorem setTotalComparisonArrowIsoEquiv_apply_symm_apply (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁)
    (e : Arrow.mk h ≅ Arrow.mk h') :
    (setTotalComparisonArrowIsoEquiv h h') ((setTotalComparisonArrowIsoEquiv h h').symm e) = e :=
  (setTotalComparisonArrowIsoEquiv h h').apply_symm_apply e

end SHIGURE.SemanticChanges
