import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleAmbient

/-! # Comparing the square ideals of the two laws (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite

/-- The first law generates an idempotent sheaf of ideals. -/
theorem idempotent :
    ((law e).generated J).square J = (law e).generated J := by
  rw [square_eq,e_mul_e]

/-- The second square ideal has only the zero section on every open. -/
theorem nil (A : Opens Point) :
    (((law eta).generated J).square J).atObj (op A) = ⊥ := by
  rw [square_eq,eta_mul_eta,generated_eq,map_zero,Ideal.span_singleton_eq_bot.mpr rfl]

/-- The infinitesimal itself survives as a nonzero global section of the ideal. -/
theorem survives :
    const W eta ∈ ((law eta).generated J).atObj (op W) ∧ const W eta ≠ 0 := by
  refine ⟨(law eta).contains J (X := op W) rfl,fun h => eta_ne_zero ?_⟩
  exact congrArg (eval (⟨vertex 0,trivial⟩ : W)) h

end SHIGURE.Triangle
