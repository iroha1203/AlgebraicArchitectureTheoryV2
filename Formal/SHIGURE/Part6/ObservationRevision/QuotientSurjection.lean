import Formal.SHIGURE.Part6.ObservationRevision.SmithQuotient

/-! # Realizing the cokernel coordinates of Theorem 19.7

## Implementation notes

For (19.6), lift each pivot residue separately and use `assemble` to append
the prescribed free coordinates. This works for empty blocks and requires
no canonical remainder operation. The inverse row transformation then
produces a right-hand side in the original basis.
-/

namespace SHIGURE.Smith.Form

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ} {D : Arithmetic R} {A : Mat R m n}
  (f : Form D A)

/-- In the Smith coordinates of (19.4), `project` reaches every tuple in (19.6)
using only the row partition and the principal ideals of the given form. -/
theorem project_surjective : Function.Surjective f.project := by
  rintro ⟨residues, free⟩
  choose x hx using fun i : Fin f.diag.rank =>
    Submodule.mkQ_surjective (Ideal.span {f.diag.entries i}) (residues i)
  refine ⟨assemble f.diag.rows x free, Prod.ext ?_ ?_⟩
  · funext i
    rw [f.project_fst, assemble_head]
    exact hx i
  · rw [f.project_snd, suffix_assemble]

/-- For Theorem 19.7, invertibility of the row operations in (19.4) lets
`obstruction` realize every tuple in (19.6) for the fixed operator. -/
theorem obstruction_surjective : Function.Surjective f.obstruction := by
  intro z
  obtain ⟨y, hy⟩ := f.project_surjective z
  refine ⟨f.change.left.inv *ᵥ y, ?_⟩
  rw [f.obstruction_apply, Matrix.mulVec_mulVec, f.change.left.val_inv, Matrix.one_mulVec, hy]

end SHIGURE.Smith.Form
