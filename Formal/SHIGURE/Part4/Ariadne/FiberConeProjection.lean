import Formal.SHIGURE.Part4.Ariadne.GapClass

/-! # Cocycle representatives on the original complexes and the integer cone -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open scoped Gap
variable {I : Type*} [AddRightCancelSemigroup I] [One I]
  (X : CochainComplex Ab.{u} I) (i : I)

/-- Use the actual kernel of the differential for calculations on elements. -/
abbrev Cocycles := (X.d i (i + 1)).hom.ker

/-- Send a closed cochain to the cycles object of the native complex. -/
def cycle (x : Cocycles X i) : X.cycles i :=
  X.cyclesMk x.val (i + 1) ((ComplexShape.up I).next_eq' rfl) x.property

/-- The cycles inclusion reads the original element. -/
theorem cycle_val (x : Cocycles X i) : X.iCycles i (cycle X i x) = x.val :=
  X.i_cyclesMk _ _ _ _

/-- The canonical map from cocycles onto actual cohomology. -/
def project : Cocycles X i →+ X.homology i :=
  AddMonoidHom.mk' (fun x => X.homologyπ i (cycle X i x)) fun x y => by
    have e : cycle X i (x + y) = cycle X i x + cycle X i y := by
      apply (AddCommGrpCat.mono_iff_injective (X.iCycles i)).mp inferInstance
      rw [map_add, cycle_val, cycle_val, cycle_val]
      rfl
    dsimp only
    rw [e, map_add]

/-- Every class is the image of a closed cochain. -/
theorem project_onto : Function.Surjective (project X i) := by
  intro q
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective (X.homologyπ i)).mp inferInstance q
  have h : X.d i (i + 1) (X.iCycles i z) = 0 :=
    ConcreteCategory.congr_hom (X.iCycles_d i (i + 1)) z
  refine ⟨⟨X.iCycles i z, h⟩, ?_⟩
  refine Eq.trans (congrArg (fun t : X.cycles i => X.homologyπ i t) ?_) hz
  apply (AddCommGrpCat.mono_iff_injective (X.iCycles i)).mp inferInstance
  exact cycle_val X i _

/-- Vanishing in any degree with a predecessor is equivalent to being
an actual differential. -/
theorem project_zero (j : I) (e : j + 1 = i) (x : Cocycles X i) :
    project X i x = 0 ↔ ∃ y : X.X j, X.d j i y = x.val := by
  let S := ShortComplex.mk _ _ (X.toCycles_comp_homologyπ j i)
  have h : S.Exact := S.exact_of_g_is_cokernel
    (X.homologyIsCokernel j i ((ComplexShape.up I).prev_eq' e))
  refine ((S.ab_exact_iff_function_exact.mp h) (cycle X i x)).trans ?_
  change (∃ y, X.toCycles j i y = cycle X i x) ↔ _
  apply exists_congr
  intro y
  rw [← ((AddCommGrpCat.mono_iff_injective (X.iCycles i)).mp
    inferInstance).eq_iff, cycle_val]
  exact iff_of_eq (congrArg (· = x.val) (ConcreteCategory.congr_hom (X.toCycles_i j i) y))

end SHIGURE.Ariadne.Recovery
