import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalComparisonPointwise

/-! # Independent original inputs and carrier readout in the full primitive groupoid

The constructor takes exactly the four component isomorphisms and the two
displayed equations. Its entire original dependent sum is recovered from
the resulting map. The actual carrier equation retains both κ transports
and the theory-square carrier cast at every original source point.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveTotalComparison

open CategoryTheory

variable {X Y : PrimitiveTotalComparisonGroupoid.{u}}

/-- Insert independent original theory and model isomorphisms with exactly
the two original component equations. -/
def mk (α : X.sourceTheory ≅ Y.sourceTheory) (β : X.targetTheory ≅ Y.targetTheory)
    (a : X.sourceModel ≅ (Theory.modelPullback α.hom).obj Y.sourceModel)
    (b : X.targetModel ≅ (Theory.modelPullback β.hom).obj Y.targetModel)
    (q : X.comparison.base ≫ β.hom = α.hom ≫ Y.comparison.base)
    (state : SetTotalComparisonData.StateSquare
      (⟨α, β, a, b⟩ : SetTotalComparisonData
        X.sourceTotal X.targetTotal Y.sourceTotal Y.targetTotal)
      X.comparison Y.comparison q) : PrimitiveTotalComparison X Y :=
  ⟨⟨α, β, a, b⟩, ⟨q, state⟩⟩

/-- The constructor retains the entire independent four-isomorphism input. -/
theorem mk_data (α : X.sourceTheory ≅ Y.sourceTheory) (β : X.targetTheory ≅ Y.targetTheory)
    (a : X.sourceModel ≅ (Theory.modelPullback α.hom).obj Y.sourceModel)
    (b : X.targetModel ≅ (Theory.modelPullback β.hom).obj Y.targetModel)
    (q : X.comparison.base ≫ β.hom = α.hom ≫ Y.comparison.base)
    (state : SetTotalComparisonData.StateSquare
      (⟨α, β, a, b⟩ : SetTotalComparisonData
        X.sourceTotal X.targetTotal Y.sourceTotal Y.targetTotal)
      X.comparison Y.comparison q) :
    (mk α β a b q state).val = ⟨α, β, a, b⟩ := rfl

/-- Reverse extraction retains the original whole dependent sum, including all inverses. -/
theorem ofHom_toHom_data (c : PrimitiveTotalComparison X Y) :
    (ofHom c.toHom).val = c.val := congrArg Subtype.val (ofHom_toHom c)

/-- The source whole total isomorphism is generated from its original independent components. -/
theorem toHom_sourceIso (c : PrimitiveTotalComparison X Y) :
    Comma.leftIso c.toHom.hom.iso = c.toRaw.val.source.toIso :=
  TotalComparison.toArrowIso_sourceIso c.toRaw

/-- The target whole total isomorphism retains its other independent components. -/
theorem toHom_targetIso (c : PrimitiveTotalComparison X Y) :
    Comma.rightIso c.toHom.hom.iso = c.toRaw.val.target.toIso :=
  TotalComparison.toArrowIso_targetIso c.toRaw

/-- The original source model map is retained at every sort and every carrier element. -/
theorem toHom_sourceState_apply (c : PrimitiveTotalComparison X Y)
    (s : X.sourceTheory.signature.SortType) (x : X.sourceModel.obj.carrier s) :
    (TotalModel.state c.toHom.hom.iso.hom.left).hom.onSort s x =
      c.val.2.2.1.hom.hom.onSort s x := rfl

/-- The other original state map is likewise retained at every original target point. -/
theorem toHom_targetState_apply (c : PrimitiveTotalComparison X Y)
    (s : X.targetTheory.signature.SortType) (x : X.targetModel.obj.carrier s) :
    (TotalModel.state c.toHom.hom.iso.hom.right).hom.onSort s x =
      c.val.2.2.2.hom.hom.onSort s x := rfl

/-- The actual state square is exactly the original carrier equation at all points;
the two state expressions retain their κ terms and the final cast is displayed. -/
theorem stateSquare_iff_forall (c : PrimitiveTotalComparison X Y)
    (q : c.val.TheorySquare X.comparison Y.comparison) :
    c.val.StateSquare X.comparison Y.comparison q ↔
      ∀ (s : X.sourceTheory.signature.SortType) (x : X.sourceModel.obj.carrier s),
        cast (congrArg
          (fun k : X.sourceTheory ⟶ Y.targetTheory =>
            ((Theory.modelPullback k).obj Y.targetModel).obj.carrier s) q.symm)
          ((c.val.rightState Y.comparison).hom.onSort s x) =
            (c.val.leftState X.comparison).hom.onSort s x :=
  c.val.stateSquare_iff_forall X.comparison Y.comparison q

/-- Recover the whole underlying actual Core map from any raw input and conversely. -/
theorem recover_actual (f : X.toCore ⟶ Y.toCore) :
    ((homEquiv X Y) ((setTotalComparisonChangeHomEquiv X.comparison Y.comparison).symm f)).hom = f :=
  (setTotalComparisonChangeHomEquiv X.comparison Y.comparison).apply_symm_apply f

end SHIGURE.SemanticChanges.PrimitiveTotalComparison
