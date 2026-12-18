import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawTangent
import Mathlib.Algebra.Field.ZMod

/-! # The two directions over the binary field in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z

namespace Test

/-- One nonzero direction lifts through the projection of charts,
the other is missed even though both are based deformations. -/
theorem directions :
    compare (ZMod 2) (line _ 1) = plane _ ![1,0] ∧
      ¬ ∃ u, compare (ZMod 2) (line _ u) = plane _ ![0,1] := by
  simp only [comparison,horizontal_apply]
  refine ⟨True.intro,?_⟩
  rintro ⟨u,h⟩
  exact zero_ne_one (congrFun ((plane (ZMod 2)).injective h) 1)

end Test

end SHIGURE.AxisLaw
