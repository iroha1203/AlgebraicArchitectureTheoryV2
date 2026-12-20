import Formal.SHIGURE.Part6.RepairObservation.Linear.Complex
import Formal.SHIGURE.Part6.RepairObservation.Linear.Evidence
import Formal.SHIGURE.Part5.Diagnostics.PeriodSpan

/-! # Dual evidence and the period of an obstruction

Sections 21.2 and 20.5. The admissible probes are the actual dual cycles
of the two-term complex. Their evaluations descend to homology as in
Theorem 16.15.

## Implementation notes

We use the degree-one dual chain differential. The formula for pairing
with a representative then follows from the comparison of Chapter 16.
We keep the family of observed cycles arbitrary, even when the residual
space is finite dimensional. The spanning criterion is used only for the
conclusion about a prescribed family.
-/

noncomputable section
namespace SHIGURE.Correction

open Diagnostic Diagnostic.Period Module

universe u
variable {R V : Type*} {H Y : Type u} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)

/-- Section 21.2. The dual cycle equation is exactly the left kernel
condition on the original correction operator. -/
theorem mem_cycle (ψ : Dual R Y) :
    ψ ∈ Cycle E.complex 1 ↔ ψ.comp E.D = 0 := by
  rw [Cycle, LinearMap.mem_ker]
  change (E.complex.d 0 1).hom.dualMap ψ = 0 ↔ _
  rw [E.complex_zero]
  rfl

/-- An annihilating linear functional gives a dual cycle of the actual
complex without passing through any choice of basis. -/
def cycle (ψ : Dual R Y) (h : ψ.comp E.D = 0) : Cycle E.complex 1 :=
  ⟨ψ, (E.mem_cycle ψ).mpr h⟩

/-- The cycle acts on the original residual by the supplied functional. -/
theorem cycle_apply (ψ : Dual R Y) (h : ψ.comp E.D = 0) (y : Y) :
    (E.cycle ψ h).val y = ψ y := rfl

/-- The actual period observation of the residual class. -/
def period (v : V) (z : Cycle E.complex 1) : R :=
  pairing E.complex 1 (E.cohomology (E.obstruction v))
    (chainClass (dualChain E.complex) 1 z)

/-- Section 21.2. Adding the known constant to a single linear reply
recovers the period of the obstruction. -/
theorem period_eq (v : V) (z : Cycle E.complex 1) :
    E.period v z = z.val E.b + z.val (E.B v) := by
  rw [period, E.cohomology_obstruction, pairing_class, E.closed_val, E.rhs_apply, map_add]

/-- Comparison with the permitted query indexed by an annihilator. -/
theorem period_query (v : V) (ψ : Dual R Y) (h : ψ.comp E.D = 0) :
    E.period v (E.cycle ψ h) = ψ E.b + (ψ.comp E.B) v :=
  E.period_eq v _

/-- All periods of a difference vanish precisely on the decision kernel. -/
theorem period_difference (v w : V) :
    (∀ z, E.period v z = E.period w z) ↔ E.direction (v - w) = 0 := by
  rw [← E.all_zero_iff]
  constructor
  · intro h ψ hψ
    rw [map_sub, map_sub, sub_eq_zero]
    have he := h (E.cycle ψ hψ)
    rw [E.period_query, E.period_query] at he
    exact add_left_cancel he
  · intro h z
    rw [E.period_eq, E.period_eq]
    apply congrArg (_ + ·)
    have hz := h z.val ((E.mem_cycle z.val).mp z.property)
    rw [map_sub, map_sub, sub_eq_zero] at hz
    exact hz

variable [FiniteDimensional R Y] {I : Type*} (z : I → Cycle E.complex 1)
  (spans : Submodule.span R (Set.range (fun i => chainClass _ 1 (z i))) = ⊤)

include spans in
/-- Section 21.2. The selected periods determine the whole obstruction. -/
theorem recover_obstruction (v w : V) :
    (∀ i, E.period v (z i) = E.period w (z i)) ↔
      E.obstruction v = E.obstruction w := by
  constructor
  · intro h
    haveI : FiniteDimensional R (E.complex.X 1) := inferInstanceAs (FiniteDimensional R Y)
    apply E.cohomology.injective
    apply sub_eq_zero.mp
    apply (separates_iff_span E.complex 1 z).mpr spans
    intro i
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h i
  · intro h i
    rw [period, period, h]

include spans in
/-- Solvability is detected by vanishing of the selected periods. -/
theorem solvable_iff_period (v : V) :
    E.Solvable v ↔ ∀ i, E.period v (z i) = 0 := by
  rw [E.solvable_iff]
  constructor
  · intro h i
    rw [period, h, map_zero, map_zero, LinearMap.zero_apply]
  · intro h
    haveI : FiniteDimensional R (E.complex.X 1) := inferInstanceAs (FiniteDimensional R Y)
    apply E.cohomology.injective
    rw [map_zero]
    exact (separates_iff_span E.complex 1 z).mpr spans _ h

end SHIGURE.Correction
