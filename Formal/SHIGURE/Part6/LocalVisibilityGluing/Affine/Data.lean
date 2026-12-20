import Formal.SHIGURE.Part6.LocalVisibilityGluing.LocalCandidates
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.AffineSystems

/-! # Finite affine input for public completion

Proposition 20.26, data independent of the chosen public readings.

## Implementation notes

Each patch carries an existing Smith affine system. Its lattice of
candidates and its local Law equations remain separate. The two matrices
for a shared value read from the original patch coordinates, allowing
different dimensions and choices of coordinates on the two sides. The
matrix columns may be redundant, even when the coefficient ring is a
field. No solution or diagonalization is part of the input.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith

universe r i d
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d}

/-- The fixed patches and overlaps of Proposition 20.26. -/
@[ext]
structure Data (R : Type r) (I : Type i) (E : Type d) where
  /-- Number of state coordinates on a patch. -/
  n : I → ℕ
  /-- Number of generators of the initial affine candidate set. -/
  m : I → ℕ
  /-- Number of local Law equations. -/
  p : I → ℕ
  /-- Affine origin, generators, Law coefficient matrix and target. -/
  system : ∀ i, System R (p i) (n i) (m i)
  /-- First endpoint of the overlap. -/
  left : E → I
  /-- Second endpoint of the overlap. -/
  right : E → I
  /-- Shared coordinate dimension. -/
  w : E → ℕ
  /-- Shared restriction from the first patch. -/
  first : ∀ d, Mat R (w d) (n (left d))
  /-- Shared restriction from the second patch. -/
  second : ∀ d, Mat R (w d) (n (right d))

namespace Data

variable (D : Data R I E)

/-- All candidates of (20.5), before imposing the Law equations. -/
abbrev X (i : I) :=
  ↥(Set.range (D.system i).point)

/-- The actual affine candidate for a given parameter of Proposition 20.26. -/
def candidate (i : I) (t : Fin (D.m i) → R) : D.X i :=
  ⟨(D.system i).point t, t, rfl⟩

/-- Candidate coordinates are the given origin plus the specified change. -/
theorem candidate_val (i : I) (t : Fin (D.m i) → R) :
    (D.candidate i t).val = (D.system i).origin + (D.system i).generators *ᵥ t := rfl

/-- The local evaluation is the entire residual, including the target. -/
def e (i : I) (x : D.X i) : Fin (D.p i) → R :=
  (D.system i).constraints *ᵥ x.val - (D.system i).target

/-- The allowed values in this specialization of Construction 20.21 are zero. -/
def F (i : I) : Set (D.X i) := lawful D.e (fun _ => {0}) i

/-- Membership in the local solution set is exactly the specified system
on the underlying coordinates. -/
theorem mem_F (i : I) (x : D.X i) :
    x ∈ D.F i ↔ (D.system i).constraints *ᵥ x.val = (D.system i).target :=
  sub_eq_zero

/-- The affine system API and the local solutions have the same elements. -/
theorem admits_iff (i : I) (x : Fin (D.n i) → R) :
    (D.system i).Admits x ↔ ∃ y : D.F i, y.val.val = x := by
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    exact ⟨⟨D.candidate i t, (D.mem_F i _).mpr h⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨t, ht⟩ := y.val.property
    exact ⟨⟨t, ht.symm⟩, (D.mem_F i _).mp y.property⟩

/-- Return a computed admissible vector as an actual local solution.
The parameter witness remains in a proposition, so no choice is needed. -/
def solution (i : I) (x : Fin (D.n i) → R) (h : (D.system i).Admits x) : D.F i :=
  ⟨⟨x, h.1.imp fun _ ht => ht.symm⟩, (D.mem_F i _).mpr h.2⟩

/-- Conversion from a computed solution preserves every original coordinate. -/
theorem solution_val (i : I) (x : Fin (D.n i) → R) (h : (D.system i).Admits x) :
    (D.solution i x h).val.val = x := rfl

/-- The shared restriction data in (20.7), obtained directly from the
two families of linear restrictions. -/
@[simps]
def shared : Shared D.X (fun d => Fin (D.w d) → R) where
  left := D.left
  right := D.right
  first d x := D.first d *ᵥ x.val
  second d x := D.second d *ᵥ x.val

variable {b : I → ℕ} {q : E → ℕ}

/-- Local readings for the selected public matrices of Proposition 20.26. -/
def r (B : ∀ i, Mat R (b i) (D.n i)) (i : I) (x : D.X i) : Fin (b i) → R :=
  B i *ᵥ x.val

/-- Shared readings for the selected public matrices of Proposition 20.26. -/
def u (Q : ∀ d, Mat R (q d) (D.w d)) (d : E) (y : Fin (D.w d) → R) : Fin (q d) → R :=
  Q d *ᵥ y

/-- The public match at a single overlap in (20.7) uses precisely these
two matrix evaluations. -/
theorem mem_published (Q : ∀ d, Mat R (q d) (D.w d)) (x : ∀ i, D.F i) :
    x ∈ D.shared.published D.F (D.u Q) ↔
      ∀ d, Q d *ᵥ (D.first d *ᵥ (x (D.left d)).val.val) =
        Q d *ᵥ (D.second d *ᵥ (x (D.right d)).val.val) := Iff.rfl

/-- The actual match in (20.7) is independent of any public matrices. -/
theorem mem_actual (x : ∀ i, D.F i) :
    x ∈ D.shared.actual D.F ↔
      ∀ d, D.first d *ᵥ (x (D.left d)).val.val =
        D.second d *ᵥ (x (D.right d)).val.val := Iff.rfl

end Data
end SHIGURE.LocalVisibility.Affine
