import Formal.SHIGURE.Part5.Geometry.BettiMinor

/-! # Rank by minors, including degree zero

## Implementation notes

Part V's Betti calculation proves the exact lower rank test by an arbitrary
nonzero minor. We pair it with failure at the next degree. For a ring-valued
point the higher equations remain literal equalities and a selected determinant
must be a unit. This distinction is needed over nonreduced chart rings.
-/

namespace SHIGURE.RepairCharts

open Matrix SHIGURE.Diagnostic.Betti

/-- A specified ordered selection of rows and columns for Proposition 21.13.
Repeated indices cause no difficulty in the determinantal equations. -/
structure Pivot (I : Type*) (N : Type*) (r : ℕ) where
  /-- The selected row indices. -/
  row : Fin r → I
  /-- The selected column indices. -/
  col : Fin r → N

variable {I : Type*} {N : Type*} {R : Type*} [CommRing R] {r : ℕ}

/-- Every minor of the indicated degree vanishes in the coefficient ring. -/
def Vanishes (A : Matrix I N R) (d : ℕ) : Prop :=
  ∀ (i : Fin d → I) (j : Fin d → N), minor A i j = 0

/-- Specialization of an arbitrary determinantal equation, also into
a ring with nilpotents. -/
theorem Vanishes.map {A : Matrix I N R} {d : ℕ} (h : Vanishes A d)
    {S : Type*} [CommRing S] (φ : R →+* S) : Vanishes (A.map φ) d := by
  intro i j
  have e : φ (minor A i j) = minor (A.map φ) i j := φ.map_det (A.submatrix i j)
  rw [← e, h, map_zero]

/-- All first minors vanish precisely for the zero matrix, even over
a nonreduced ring. -/
theorem vanishes_one_iff (A : Matrix I N R) : Vanishes A 1 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have t := h (fun _ => i) (fun _ => j)
    rw [minor, det_fin_one] at t
    exact t
  · rintro rfl i j
    rw [minor, det_fin_one]
    rfl

namespace Pivot

variable (p : Pivot I N r) (A : Matrix I N R)

/-- The square pivot block P in (21.12). -/
def block : Matrix (Fin r) (Fin r) R := A.submatrix p.row p.col

/-- The defining equations and one principal open of a rank chart. -/
structure Valid : Prop where
  /-- The chosen determinant has an inverse in the current ring. -/
  unit : IsUnit (p.block A).det
  /-- The equations of the closed rank subscheme hold in the ring itself. -/
  higher : Vanishes A (r + 1)

/-- The chart hypotheses are preserved by all further changes of coefficients. -/
theorem Valid.map {p : Pivot I N r} {A : Matrix I N R} (h : p.Valid A)
    {S : Type*} [CommRing S] (φ : R →+* S) : p.Valid (A.map φ) := by
  refine ⟨?_, h.higher.map φ⟩
  have e : φ (p.block A).det = (p.block (A.map φ)).det := φ.map_det (p.block A)
  rw [← e]
  exact h.unit.map φ

/-- Theorem 21.12 takes the minor of order zero to be 1. -/
theorem det_zero (p : Pivot I N 0) : (p.block A).det = 1 := det_isEmpty

/-- The zero rank chart imposes precisely that the matrix be zero. -/
theorem valid_zero_iff (p : Pivot I N 0) : p.Valid A ↔ A = 0 := by
  constructor
  · intro h
    exact (vanishes_one_iff A).mp h.higher
  · intro h
    exact ⟨by rw [p.det_zero]; exact isUnit_one, (vanishes_one_iff A).mpr h⟩

end Pivot

variable {k : Type*} [Field k] [Fintype I] [Fintype N]

/-- Upper rank test by the vanishing of every higher minor. -/
theorem vanishes_iff (A : Matrix I N k) (r : ℕ) : Vanishes A (r + 1) ↔ A.rank ≤ r := by
  rw [← Nat.not_lt, Nat.lt_iff_add_one_le, le_rank_iff]
  simp [Vanishes]

/-- Theorem 21.12, rank r is precisely the conjunction of the higher
equations and existence of a selected nonzero minor of degree r. -/
theorem rank_eq_iff (A : Matrix I N k) (r : ℕ) :
    A.rank = r ↔ ∃ p : Pivot I N r, p.Valid A := by
  constructor
  · intro h
    obtain ⟨i, j, hn⟩ := (le_rank_iff A r).mp h.ge
    exact ⟨⟨i, j⟩, isUnit_iff_ne_zero.mpr hn, (vanishes_iff A r).mpr h.le⟩
  · rintro ⟨p, hp⟩
    exact le_antisymm ((vanishes_iff A r).mp hp.higher)
      ((le_rank_iff A r).mpr ⟨p.row, p.col, hp.unit.ne_zero⟩)

end SHIGURE.RepairCharts
