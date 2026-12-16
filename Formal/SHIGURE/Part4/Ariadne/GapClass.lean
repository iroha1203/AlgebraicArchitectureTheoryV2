import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # Reading vanishing of the overlap class in Theorem 11.6

## Implementation notes

Project an actual cocycle directly to mathlib homology. Using the
cokernel of the incoming differential on cycles avoids making any
choice of representatives when applying the connecting homomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.Gap
open CategoryTheory
universe u
/-- For the concrete long exact sequence take the identity on abelian groups. -/
scoped instance selfForget : HasForget₂ Ab.{u} Ab.{u} := ⟨𝟭 _, rfl⟩
/-- The identity is additive. -/
scoped instance selfAdditive : (forget₂ Ab.{u} Ab.{u}).Additive :=
  inferInstanceAs (𝟭 Ab.{u}).Additive
/-- The identity preserves the homology used by the connecting map. -/
scoped instance selfHomology : (forget₂ Ab.{u} Ab.{u}).PreservesHomology :=
  inferInstanceAs (𝟭 Ab.{u}).PreservesHomology

variable (C : CochainComplex Ab.{u} ℕ)

/-- The class of an element killed by the next differential. -/
def cls (n : ℕ) (x : C.X n) (hx : C.d n (n + 1) x = 0) : C.homology n :=
  C.homologyπ n (C.cyclesMk x (n + 1) ((ComplexShape.up ℕ).next_eq' rfl) hx)

/-- In positive degrees, vanishing is precisely solvability at the preceding degree. -/
theorem cls_zero_iff (n : ℕ) (x : C.X (n + 1)) (hx : C.d (n + 1) (n + 2) x = 0) :
    cls C (n + 1) x hx = 0 ↔ ∃ y : C.X n, C.d n (n + 1) y = x := by
  let S := ShortComplex.mk _ _ (C.toCycles_comp_homologyπ n (n + 1))
  have h : S.Exact := S.exact_of_g_is_cokernel
    (C.homologyIsCokernel n (n + 1) ((ComplexShape.up ℕ).prev_eq' rfl))
  let z := C.cyclesMk x (n + 2) ((ComplexShape.up ℕ).next_eq' rfl) hx
  have hz : C.iCycles (n + 1) z = x := C.i_cyclesMk x _ _ hx
  refine ((S.ab_exact_iff_function_exact.mp h) z).trans ?_
  change (∃ y, C.toCycles n (n + 1) y = z) ↔ _
  apply exists_congr
  intro y
  rw [← ((AddCommGrpCat.mono_iff_injective (C.iCycles (n + 1))).mp
    inferInstance).eq_iff, hz]
  exact iff_of_eq (congrArg (· = x) (ConcreteCategory.congr_hom (C.toCycles_i n (n + 1)) y))

end SHIGURE.Ariadne.Gap
