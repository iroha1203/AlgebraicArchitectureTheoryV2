import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLaw
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleIdeal

/-! # The common ambient ring sheaf in Example 12.14 -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite

/-- Give the ring of eight elements the discrete topology. -/
scoped instance ringTopology : TopologicalSpace Ring := ⊥

/-- The induced functions are locally constant. -/
scoped instance discreteRing : DiscreteTopology Ring := ⟨rfl⟩

/-- The fixed ambient ring sheaf for the two laws. -/
abbrev ambient := sections Ring

/-- The first and the second constant residual are different
on the same global domain of the same ring sheaf. -/
theorem distinct : const W e ≠ const W eta := by
  intro h
  have he := congrArg (eval (⟨vertex 0,trivial⟩ : W)) h
  exact one_ne_zero (α := ZMod 2) (congrArg Prod.fst he)

end SHIGURE.Triangle
