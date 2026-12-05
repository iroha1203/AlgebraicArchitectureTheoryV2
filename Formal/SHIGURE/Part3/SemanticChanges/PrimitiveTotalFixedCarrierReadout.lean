import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalFixedInterpretation

/-! # Original target carrier values of fixed-interpretation comparisons

This leaf separates the dependent target-carrier normalization from the
independent comparison construction and whole-endpoint recovery API.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}} {i : Interpretation S T}

/-- Target composition in the actual total square retains every original target carrier value. -/
theorem fixedPrimitiveRawComparison_target_square_apply {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) (s : S.signature.SortType) (x : X.source.obj.carrier s) :
    (TotalModel.state ((fixedPrimitiveObject X).comparison ≫
      (fixedPrimitiveArrowIso c).hom.right)).hom.onSort s x =
      c.targetIso.hom.hom.onSort (i.onSort s) (X.comparison.onSort s x) :=
  primitiveTotal_comp_inclusion_apply X.comparison c.targetIso.hom s x

end SHIGURE.SemanticChanges
