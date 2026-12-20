import Formal.SHIGURE.Part6.OverwritePareto.Plans.Input
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalInteger

/-! # Residues cannot determine an unbounded shift

## Implementation notes

Theorem 21.34, prescribed integer overwrites. The unknown shift can
be any signed integer. A single residue cannot recover its full value
even when it is the only question available. The same observation
becomes sufficient at modulus zero, which denotes an exact reading.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Correction.Effective Query Query.Decision Matrix

/-- A single unit row with the specified modulus. -/
abbrev question (m : ℤ) : Rows ℤ (Fin 1) 1 := ⟨1, fun _ => m⟩

/-- With only one possible query we supply its original name. -/
def runInteger (m : ℤ) :=
  (data ℤ).integerWrites designated key rows (line ℤ) (question m) [0] (by decide)

/-- The procedure passes with the exact reading and fails for
every nonzero modulus, even when that reading is available. -/
theorem integer_first (m : ℤ) :
    (∃ d, runInteger m false [0] = some d) ↔ m = 0 := by
  have h := (data ℤ).integerWrites_spec designated key rows (line ℤ) (question m) [0]
    (by decide)
  refine (h.some_iff false [0]).trans ((needs_input ℤ _).trans ?_)
  constructor
  · intro inj
    let x : domain (line ℤ) := ⟨fun _ => m, line_mem ℤ _⟩
    let y : domain (line ℤ) := ⟨0, line_mem ℤ _⟩
    have e : x = y := by
      apply inj
      apply observe_eq_iff.mpr
      intro j _
      change (question m).ask j x.val = (question m).ask j 0
      rw [map_zero, Rows.ask_zero_iff]
      change m ∣ ((1 : Smith.Mat ℤ 1 1) *ᵥ x.val) j
      rw [one_mulVec]
    exact congrArg (fun v : domain (line ℤ) => v.val 0) e
  · rintro rfl x y he
    have h₀ := observe_eq_iff.mp he 0 (List.mem_toFinset.mpr (by simp))
    have e := congrArg ((question 0).liftAnswer 0) h₀
    rw [Rows.lift_exact _ _ rfl, Rows.lift_exact _ _ rfl] at e
    change ((1 : Smith.Mat ℤ 1 1) *ᵥ x.val) 0 = ((1 : Smith.Mat ℤ 1 1) *ᵥ y.val) 0 at e
    rw [one_mulVec, one_mulVec] at e
    apply Subtype.ext
    ext i
    rwa [Subsingleton.elim i 0]

/-- The concrete second designation never requires any query. -/
theorem integer_both (m : ℤ) : ∃ d, runInteger m true [] = some d :=
  (((data ℤ).integerWrites_spec designated key rows (line ℤ) (question m)
    [0] (by decide)).some_iff true []).mpr (common_zero ℤ _)

end SHIGURE.Ariadne.Overwrite.FiniteParallel
