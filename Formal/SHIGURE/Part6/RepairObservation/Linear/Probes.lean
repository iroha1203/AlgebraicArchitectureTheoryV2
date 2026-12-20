import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Periods
import Formal.SHIGURE.Part6.RepairObservation.Linear.Period

/-! # Period readings of the actual correction quotient

The end of Section 20.5 and Section 21.2. We identify the dual homology
with the dual of the obstruction quotient. The given spanning hypothesis
can therefore be checked in either space. The comparison of the zero
class with solvability is derived from the original correction equation.
-/

noncomputable section
namespace SHIGURE.Correction

open Diagnostic Diagnostic.Period Module

universe u
variable {R V : Type*} {H Y : Type u} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)

/-- Dual classes act on the actual quotient of the residual space by
the correction image. -/
def obstructionDual :
    (dualChain E.complex).homology 1 ≃ₗ[R] Dual R (Y ⧸ E.D.range) :=
  (dualHomologyEquiv E.complex 1).trans E.cohomology.dualMap

/-- The resulting functional on a residual class is the period used
in the feasibility test. -/
theorem obstructionDual_apply (z : Cycle E.complex 1) (v : V) :
    E.obstructionDual (chainClass _ 1 z) (E.obstruction v) = E.period v z := rfl

variable {I : Type*} (z : I → Cycle E.complex 1)

/-- Spanning the dual of the quotient is exactly the dual homology
spanning criterion of Theorem 16.15. -/
theorem span_dual_iff :
    Submodule.span R (Set.range (fun i => E.obstructionDual (chainClass _ 1 (z i)))) = ⊤ ↔
      Submodule.span R (Set.range (fun i => chainClass _ 1 (z i))) = ⊤ := by
  rw [← Submodule.map_eq_top_iff (e := E.obstructionDual)
    (p := Submodule.span R (Set.range (fun i => chainClass _ 1 (z i)))),
    Submodule.map_span, ← Set.range_comp']
  rfl

/-- These are the readings of Construction 20.1 evaluated on the
specified obstruction class under the comparison of Section 21.2. -/
theorem period_readings (v : V) :
    Query.Periods.readings z (E.cohomology (E.obstruction v)) =
      fun i => E.period v (z i) := rfl

variable [FiniteDimensional R Y]
  (spans : Submodule.span R (Set.range
    (fun i => E.obstructionDual (chainClass _ 1 (z i)))) = ⊤)

include spans in
/-- The comparison supplies both directions of the zero test required
at the end of Section 20.5, hence the periods determine feasibility. -/
theorem period_sufficient :
    Query.Sufficient (fun v i => E.period v (z i)) E.Solvable := by
  haveI : FiniteDimensional R (E.complex.X 1) := inferInstanceAs (FiniteDimensional R Y)
  refine Query.Periods.sufficient_of_comparison z E.Solvable
    (fun v => E.cohomology (E.obstruction v)) ?_ ((E.span_dual_iff z).mp spans)
  intro v
  rw [E.solvable_iff, map_eq_zero_iff _ E.cohomology.injective]

include spans in
/-- Solvability in the stated dual formulation. The probes are linear
queries on the unknown input, with a known offset from the residual. -/
theorem solvable_iff_probes (v : V) :
    E.Solvable v ↔ ∀ i, (z i).val E.b + ((z i).val.comp E.B) v = 0 := by
  rw [E.solvable_iff_period z ((E.span_dual_iff z).mp spans)]
  exact forall_congr' fun i => (congrArg (· = (0 : R)) (E.period_eq v (z i))).to_iff

end SHIGURE.Correction
