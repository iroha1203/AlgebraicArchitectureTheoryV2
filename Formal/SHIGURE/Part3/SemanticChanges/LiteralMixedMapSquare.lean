import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFixedMaps

/-! # The original raw H square for every actual mixed arrow

Construction 7.5 requires comparison arrows to commute with all the added
map symbols. Their ordinary total-operation preservation already gives
that square at every original source-variable input. No square certificate
is added as an input to the actual mixed arrow.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5: every actual mixed arrow generates the original H square on all variable sorts and all original inputs. -/
theorem readVariableMaps_comm (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') (s : VariableSort P)
    (x : (readSource f D C).model.obj.carrier s.val) :
    readVariableMaps f D C' s ((readSourceMap f D g).modelHom.hom.onSort s.val x) =
      (readTargetMap f D g).modelHom.hom.onSort
        (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s.val) (readVariableMaps f D C s x) := by
  rw [readVariableMaps_apply, readSourceMap_apply, readTargetMap_apply, readVariableMaps_apply]
  simpa only [Assignment.map_cons, Assignment.map_empty] using
    (g.modelHom.hom.total_comm (.inr s) (Assignment.cons x Assignment.empty)).symm

end SHIGURE.SemanticChanges.LiteralMixed
