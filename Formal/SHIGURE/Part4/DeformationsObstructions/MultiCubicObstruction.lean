import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicTangent
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicSolution
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiQuotient

/-! # The obstruction set of the actual hypersurface of Example 12.17 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Cubic
variable (k : Type) [CommRing k]

/-- All pairs have vanishing mixed class in the obstruction space of
the displayed hypersurface. -/
theorem pairs_zero (i j : Fin 3) :
    mixed (presentation k) (vector k i) (vector k j) = 0 := by
  obtain ⟨x,h,e⟩ := pair_solution k i j
  apply (pair_exists _ _ _).mp
  refine ⟨point x h,0,fun t => ?_⟩
  rw [at_zero,point_apply]
  exact congrFun e t

/-- The triple obstruction set is nonempty but does not contain zero. -/
theorem contrast [Nontrivial k] :
    let D := attainable (presentation k) (vector k 0) (vector k 1) (vector k 2)
    D.Nonempty ∧ 0 ∉ D := by
  obtain ⟨c⟩ := (corrections_iff _ _ _ _).mpr
    ⟨pairs_zero k 0 1,pairs_zero k 0 2,pairs_zero k 1 2⟩
  refine ⟨⟨_,c,rfl⟩,fun h => ?_⟩
  obtain ⟨f,a,b,d,t,hf⟩ := (triple_iff _ _ _ _).mpr h
  apply impossible k
  rw [at_zero] at hf
  exact ⟨_,solution f,a,b,d,t,funext hf⟩

end Cubic

end SHIGURE.Mixed
