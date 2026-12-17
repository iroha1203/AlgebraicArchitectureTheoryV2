import Formal.SHIGURE.Part4.Ariadne.DemandCriterion
import Formal.SHIGURE.Part4.Ariadne.RepairExample
import Formal.SHIGURE.Part4.Ariadne.ScalarExample

/-! # The same demand before and after allowing the second loop in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Demand
universe u
variable (k : Type u) [Field k] (g : Multiplicative k)

/-- With the first loop fixed and the second forbidden, the reference
operations cannot realize a nonidentity face comparison. -/
theorem demand_notMem_empty (hg : g ≠ 1) :
    demand k layout (selection (Multiplicative k)) (scalar_linear k) (fixed_loop g) ∉
      available k layout (selection (Multiplicative k)) (scalar_linear k) ∅ := by
  intro h
  obtain ⟨A⟩ := (Demand.repair_iff k layout (selection (Multiplicative k))
    (scalar_linear k) cells_isFinite (fixed_loop g) ∅).mpr h
  exact (no_repair g hg).false A

/-- The zero class would be available even without the candidate,
so the comparison survives projection to the cokernel. -/
theorem demand_ne_zero (hg : g ≠ 1) :
    demand k layout (selection (Multiplicative k)) (scalar_linear k) (fixed_loop g) ≠ 0 := by
  intro h
  apply demand_notMem_empty k g hg
  rw [h]
  exact Submodule.zero_mem _

/-- The actual repair changing only the second loop realizes the
original demand once that candidate is permitted. -/
theorem demand_mem_univ :
    demand k layout (selection (Multiplicative k)) (scalar_linear k) (fixed_loop g) ∈
      available k layout (selection (Multiplicative k)) (scalar_linear k) Set.univ :=
  (Demand.repair_iff k layout (selection (Multiplicative k))
    (scalar_linear k) cells_isFinite (fixed_loop g) Set.univ).mp ⟨repair g⟩

/-- Keep the first loop fixed, making the second always allowed. -/
def rightAlways : Layout cells where
  P := layout.P
  candidates := ∅
  outside _ h := False.elim h

/-- Theorem 11.8. With the same defect and the same fixed loop,
the second loop now kills the demand in the initial quotient. -/
theorem demand_always :
    demand k rightAlways (selection (Multiplicative k)) (scalar_linear k)
      (H := frame g) (fixed_loop g) = 0 := by
  rw [demand, ← LinearMap.mem_ker, ker_project]
  exact ⟨⟨⟨rightOnly g, discarded g⟩, fun d => False.elim d.property⟩,
    Subtype.ext (right_equation g)⟩

end SHIGURE.Ariadne.ReferenceExample
