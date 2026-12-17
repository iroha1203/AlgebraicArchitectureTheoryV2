import Formal.SHIGURE.Part4.DeformationsObstructions.SagaOrbitAction

/-! # Simple transitivity on occupied semantic fibers in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

universe a b
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}
namespace Actions
variable {L : Reading P E} (D : Actions.{u,v,w,t,r,s,a,b} L)
attribute [local instance] words quotientAction

/-- The first completeness test makes each stabilizer of `quotientAction` trivial. -/
theorem quotient_fixed_zero (A : Cᵒᵖ) (h : (L.extend A).ker ≤ P.rel A)
    (q : P.Group A) (x : D.X.obj A) (hq : q +ᵥ x = x) : q = 0 := by
  obtain ⟨g, rfl⟩ := P.project_onto A q
  rw [D.project_vadd] at hq
  exact (P.project_zero A g).mpr ((D.stabilizer A h g x).mp hq)

/-- Original word transitivity already gives surjectivity of the semantic orbit map. -/
theorem quotient_orbit_surjective (A : Cᵒᵖ) (x : D.X.obj A) :
    Function.Surjective fun q : P.Group A => q +ᵥ x := by
  intro y
  obtain ⟨g, hg⟩ := D.move A x y
  exact ⟨P.project A g, (D.project_vadd A g x).trans hg⟩

/-- Theorem 12.6 gives simple transitivity at each point using only the kernel
inclusion from hypothesis 5, together with the original actions and comparison. -/
theorem quotient_orbit (A : Cᵒᵖ) (h : (L.extend A).ker ≤ P.rel A) (x : D.X.obj A) :
    Function.Bijective fun q : P.Group A => q +ᵥ x := by
  refine ⟨?_, D.quotient_orbit_surjective A x⟩
  intro q r he
  change q +ᵥ x = r +ᵥ x at he
  apply sub_eq_zero.mp
  apply D.quotient_fixed_zero A h (q - r) x
  rw [sub_eq_neg_add, add_vadd, he, ← add_vadd, neg_add_cancel, zero_vadd]

end Actions

end SHIGURE.Saga
