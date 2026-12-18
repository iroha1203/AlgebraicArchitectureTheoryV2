import Formal.SHIGURE.Part6.ObservationRevision.SmithQuotient
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm

/-! # The doubling operator of §19.3

## Implementation notes

Use the same identity reduction for all three right-hand sides. The
explicit solution sets make the change of fiber visible even though
the row and column operations are unchanged.
-/

namespace SHIGURE.Smith.Doubling
open Matrix

/-- The matrix of p ↦ 2p. -/
def twice : Mat ℤ 1 1 := Matrix.of fun _ _ => 2

/-- This operator already has positive diagonal entry 2. -/
def form : Form integerStrategy.toArithmetic twice where
  mat := twice
  change := Transform.refl twice
  diag :=
    { rank := 1
      rows := le_rfl
      cols := le_rfl
      entries := fun _ => 2
      normal := fun _ => (integer_normal _).mpr (by decide)
      chain := fun _ _ _ => dvd_refl _
      apply := by decide }

/-- All solutions for a specified integer right-hand side. -/
theorem fiber (b : ℤ) (x : Fin 1 → ℤ) :
    twice *ᵥ x = (fun _ => b) ↔ 2 * x 0 = b := by
  simp [twice, funext_iff, Matrix.mulVec, dotProduct]

/-- An even right-hand side has exactly one solution. -/
theorem even (p : ℤ) :
    {x | twice *ᵥ x = fun _ => 2 * p} = {fun _ => p} := by
  ext x
  rw [Set.mem_setOf, fiber, Set.mem_singleton_iff]
  simp [funext_iff]

/-- Updating the right-hand side from 2 to 4 changes the unique solution. -/
theorem update :
    {x | twice *ᵥ x = fun _ => 2} = {fun _ => 1} ∧
    {x | twice *ᵥ x = fun _ => 4} = {fun _ => 2} := ⟨even 1, even 2⟩

/-- The same form accepts 2 and 4 but rejects 3. -/
theorem tests :
    form.Consistent (fun _ => 2) ∧ form.Consistent (fun _ => 4) ∧
    ¬ form.Consistent (fun _ => 3) := by
  simp only [← Form.exists_iff, fiber]
  refine ⟨⟨fun _ => 1, rfl⟩, ⟨fun _ => 2, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  omega

/-- No parameter survives the revision to 3. -/
theorem impossible : ¬ ∃ x, twice *ᵥ x = fun _ => 3 :=
  mt (form.exists_iff _).mp tests.2.2

/-- The first obstruction coordinate is the actual residue modulo 2. -/
theorem residue (b : ℤ) :
    (form.obstruction (fun _ => b)).1 ⟨0, by decide⟩ = (Ideal.span {(2 : ℤ)}).mkQ b := by
  rw [Form.obstruction_apply, Form.project_fst,
    show form.change.left.val = 1 from rfl, Matrix.one_mulVec]
  rfl

end SHIGURE.Smith.Doubling
