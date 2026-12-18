import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleTriple

/-! # Repeated indices in the full Čech complex (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- Repeating the first index gives a nonempty overlap. -/
theorem repeated (i j : Fin 3) : Nonempty (region ![i,j,i]) := by
  obtain ⟨x,h,g⟩ := meet i j
  refine ⟨x,(mem_region _ _).mpr ?_⟩
  intro k
  have r : k = 0 ∨ k = 1 ∨ k = 2 :=
    (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) k
  rcases r with rfl|rfl|rfl
  · exact h
  · exact g
  · exact h

/-- Repeated triples force the diagonal and the reversed-pair identity. -/
theorem alternating (a : Array1) (h : delta nerve M 1 (table a) = 0) :
    (∀ i, a i i = 0) ∧ ∀ i j, a j i = -a i j := by
  have eqn (i j : Fin 3) : a j i - a i i + a i j = 0 := by
    obtain ⟨x⟩ := repeated i j
    exact (constant_zero _ _).mp
      ((triple a ![i,j,i]).symm.trans (congrFun h ![i,j,i])) x
  have d : ∀ i, a i i = 0 := fun i => by simpa using eqn i i
  refine ⟨d,fun i j => ?_⟩
  have e := eqn i j
  rw [d,sub_zero] at e
  exact eq_neg_of_add_eq_zero_left e

end Cohomology

end SHIGURE.Triangle
