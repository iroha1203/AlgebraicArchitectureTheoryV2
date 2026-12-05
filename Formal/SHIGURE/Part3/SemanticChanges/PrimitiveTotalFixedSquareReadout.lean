import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalFixedInterpretation

/-! # Every original fixed-interpretation square at every original carrier point

This API reads the entire actual commuting square. Its dependent carrier
normalization is isolated to keep the individual verification target small.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}} {i : Interpretation S T}

/-- Whole total-arrow equality retains the original carrier values heterogeneously. -/
private theorem fixed_total_point_heq {X Y : TotalModel.{u}} {f g : X ⟶ Y} (same : f = g)
    (s : X.base.signature.SortType) (x : X.fiber.obj.carrier s) :
    HEq ((TotalModel.state f).hom.onSort s x) ((TotalModel.state g).hom.onSort s x) := by
  cases same
  rfl

/-- Every original primitive square remains the pointwise state square after total evaluation. -/
theorem fixedPrimitiveFunctor_square_apply {X Y : PrimitiveComparisonGroupoid i}
    (f : X ⟶ Y) (s : S.signature.SortType) (x : X.source.obj.carrier s) :
    (TotalModel.state (((fixedPrimitiveFunctor i).map f).hom.iso.hom.left ≫
      (fixedPrimitiveObject Y).comparison)).hom.onSort s x =
    (TotalModel.state ((fixedPrimitiveObject X).comparison ≫
      ((fixedPrimitiveFunctor i).map f).hom.iso.hom.right)).hom.onSort s x := by
  exact eq_of_heq (fixed_total_point_heq (((fixedPrimitiveFunctor i).map f).hom.iso.hom.w) s x)


end SHIGURE.SemanticChanges
