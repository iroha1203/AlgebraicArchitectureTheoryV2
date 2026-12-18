import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorCycles

/-! # Equality of cohomology classes in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex
variable {R : Type u} [CommRing R] (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)

/-- Every class has an actual cocycle representative. -/
theorem project_onto : Function.Surjective (project X i) := by
  intro q
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (X.homologyπ i)).mp inferInstance q
  have h : X.d i (i+1) (X.iCycles i z) = 0 :=
    ConcreteCategory.congr_hom (X.iCycles_d i (i+1)) z
  refine ⟨⟨X.iCycles i z,h⟩,?_⟩
  refine Eq.trans (congrArg (fun t : X.cycles i => X.homologyπ i t) ?_) hz
  apply (ModuleCat.mono_iff_injective (X.iCycles i)).mp inferInstance
  exact cycle_val X i _

/-- Vanishing means being in the image of the preceding differential. -/
theorem project_zero (j : ℤ) (e : j+1 = i) (x : Closed X i) :
    project X i x = 0 ↔ ∃ y : X.X j, X.d j i y = x.val := by
  let S := ShortComplex.mk _ _ (X.toCycles_comp_homologyπ j i)
  have h : S.Exact := S.exact_of_g_is_cokernel
    (X.homologyIsCokernel j i ((ComplexShape.up ℤ).prev_eq' e))
  refine (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h)
    (cycle X i x)).trans ?_
  change (∃ y, X.toCycles j i y = cycle X i x) ↔ _
  apply exists_congr
  intro y
  rw [← ((ModuleCat.mono_iff_injective (X.iCycles i)).mp inferInstance).eq_iff,cycle_val]
  exact iff_of_eq (congrArg (· = x.val) (ConcreteCategory.congr_hom (X.toCycles_i j i) y))

/-- Equality can be tested on the difference of two representatives. -/
theorem project_eq (j : ℤ) (e : j+1 = i) (x y : Closed X i) :
    project X i x = project X i y ↔ ∃ z : X.X j, X.d j i z = x.val - y.val := by
  rw [← sub_eq_zero,← map_sub,project_zero X i j e]
  rfl

end SHIGURE.Milnor
