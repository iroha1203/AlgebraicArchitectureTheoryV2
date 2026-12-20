import Formal.SHIGURE.Part6.OverwritePareto.Plans.Parallel
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalInteger

/-! # A failed slope comparison is uniform impossibility

## Implementation notes

Replace the second identity slope by negation on the integer line.
At the origin the two edge operations can still agree. No choice
of translations can make them agree on every starting state, even
if both edges may be written and every observation is known.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Correction.Effective

/-- The same parameter and translations with incompatible linear parts. -/
def opposed : Primitives ℤ (Fin 1 → ℤ) (Fin 1 → ℤ) Parallel.cells :=
  { data ℤ with M := fun e => if e = f then LinearEquiv.refl ℤ _ else LinearEquiv.neg ℤ }

/-- The finite check detects the mismatch on the sole column. -/
theorem rejected : opposed.checkSlopes rows ≠ true := by
  intro h
  have he := (opposed.checkSlopes_iff rows).mp h ()
  have hv := LinearEquiv.congr_fun he (fun _ => 1)
  change opposed.M f (fun _ => 1) = opposed.M g (fun _ => 1) at hv
  have ne := congrFun hv 0
  simp only [opposed, if_neg (Ne.symm f_ne_g),
    LinearEquiv.neg_apply, Pi.neg_apply] at ne
  exact (by decide : (1 : ℤ) ≠ -1) ne

/-- No primitive replacement exists for any input or any chosen scope. -/
theorem failure (K : Finset (Edge Unit)) (v : Fin 1 → ℤ) :
    opposed.Writes K v none :=
  (opposed.writes_none K v).mpr (opposed.checkSlopes_failure rows rejected K v)

/-- Even the empty schedule gives an executable uniform answer. -/
theorem immediate {l k : ℕ} (L : Smith.System ℤ l 1 k)
    (O : Rows ℤ (Fin 1) 1) (K : Finset (Edge Unit)) :
    opposed.integerWrites (fun _ : Unit => K) key rows L O [0] (by decide) () [] =
      some (fun _ => some none) := by
  unfold integerWrites
  exact opposed.writtenSolver_mismatch _ key rows _ rejected () []

end SHIGURE.Ariadne.Overwrite.FiniteParallel
