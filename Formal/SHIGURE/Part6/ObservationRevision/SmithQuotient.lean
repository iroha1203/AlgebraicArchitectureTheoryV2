import Formal.SHIGURE.Part6.IntegerSmithNormalForm.LatticeBasis
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Span

/-! # Cokernel coordinates for Theorem 19.7

## Implementation notes

All sums are finite. We use products of the summands so that the
coordinates of a representative can be read without converting to
finitely supported functions. The first block uses the quotient module
of R by each principal ideal, keeping even the trivial unit factors.
-/

namespace SHIGURE.Smith

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ}

/-- The obstruction module of a repair operator in the original bases. -/
abbrev Coker (A : Mat R m n) := (Fin m → R) ⧸ LinearMap.range A.mulVecLin

namespace Form
variable {D : Arithmetic R} {A : Mat R m n} (f : Form D A)

/-- The cyclic summand attached to the i-th nonzero pivot. -/
abbrev Residue (i : Fin f.diag.rank) := R ⧸ (Ideal.span {f.diag.entries i} : Submodule R R)

/-- The two finite direct sums of (19.6) in product coordinates. -/
abbrev Factors := ((i : Fin f.diag.rank) → f.Residue i) × (Fin (m - f.diag.rank) → R)

/-- Take pivot residues and keep the full coordinates of the zero rows. -/
def project : (Fin m → R) →ₗ[R] f.Factors :=
  (LinearMap.pi fun i : Fin f.diag.rank =>
    (Ideal.span {f.diag.entries i}).mkQ.comp (LinearMap.proj (i.castLE f.diag.rows))).prod
  (LinearMap.pi fun i => LinearMap.proj (trailing f.diag.rows i))

/-- The obstruction of a right-hand side after applying U. -/
def obstruction : (Fin m → R) →ₗ[R] f.Factors :=
  f.project.comp f.change.left.val.mulVecLin

/-- The residue at a pivot row. -/
theorem project_fst (u : Fin m → R) (i) :
    (f.project u).1 i = (Ideal.span {f.diag.entries i}).mkQ (u (i.castLE f.diag.rows)) := rfl

/-- The free obstruction on the trailing rows. -/
theorem project_snd (u : Fin m → R) : (f.project u).2 = suffix f.diag.rows u := rfl

/-- Relate the quotient map to the row operations used by the solver. -/
theorem obstruction_apply (b : Fin m → R) :
    f.obstruction b = f.project (f.change.left.val *ᵥ b) := rfl

end Form
end SHIGURE.Smith
