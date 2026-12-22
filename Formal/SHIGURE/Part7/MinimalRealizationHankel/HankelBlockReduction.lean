import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelChartEquations

/-! # The normal form on an actual minor chart of Theorem 23.10

## Implementation notes

Select the pivot rows and columns first, keeping the original indices
on the complementary coordinates. This makes the lower right equation
of Part 6 applicable to the given Hankel matrix without a global choice
of a basis for its image. The equation and the two invertible operations
also work over the zero ring. Only the claim that a unit pivot has no
repeated indices uses a nonzero ring. On the zero ring the whole matrix
is zero and a unit minor may have arbitrarily many repeated indices.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open Matrix SHIGURE.RepairCharts

noncomputable section

variable {R : Type*} [CommRing R] {I J : Type*} {r : ℕ}
  {p : Pivot I J r} {A : Matrix I J R}

/-- Coordinates outside an ordered selection, retaining the original labels. -/
abbrev Outside (f : Fin r → I) := {i : I // ∀ a, i ≠ f a}

/-- Read the selected coordinates first and then all remaining coordinates. -/
def first (f : Fin r → I) : Fin r ⊕ Outside f → I := Sum.elim f Subtype.val

/-- For an injective selection this is an actual reordering of the whole index type. -/
theorem first_bijective {f : Fin r → I} (hf : Function.Injective f) :
    Function.Bijective (first f) := by
  constructor
  · rintro (a|i) (b|j) e
    · exact congrArg Sum.inl (hf e)
    · exact (j.property a e.symm).elim
    · exact (i.property b e).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · intro i
    by_cases h : ∃ a, i = f a
    · obtain ⟨a,rfl⟩ := h
      exact ⟨.inl a,rfl⟩
    · exact ⟨.inr ⟨i,fun a he => h ⟨a,he⟩⟩,rfl⟩

/-- Repeated row indices would already force the chosen minor to vanish. -/
theorem row_injective [Nontrivial R] (h : p.Valid A) : Function.Injective p.row := by
  intro a b he
  by_contra hab
  apply h.unit.ne_zero
  exact det_zero_of_row_eq hab (funext fun j => congrArg (fun i => A i (p.col j)) he)

/-- In all cases either every entry is zero or the two orderings really are
permutations of the row and column labels, including for a pivot of size zero. -/
theorem zero_or_reordering (h : p.Valid A) :
    A = 0 ∨ Function.Bijective (first p.row) ∧ Function.Bijective (first p.col) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Or.inl (Subsingleton.elim _ _)
  · exact Or.inr ⟨first_bijective (row_injective h),first_bijective (p.col_injective A h)⟩

/-- The selected rows and free columns. -/
def upperRight (p : Pivot I J r) (A : Matrix I J R) : Matrix (Fin r) (Outside p.col) R :=
  A.submatrix p.row Subtype.val

/-- The free rows and selected columns. -/
def lowerLeft (p : Pivot I J r) (A : Matrix I J R) : Matrix (Outside p.row) (Fin r) R :=
  A.submatrix Subtype.val p.col

/-- The submatrix of all unselected rows and columns. -/
def lowerRight (p : Pivot I J r) (A : Matrix I J R) : Matrix (Outside p.row) (Outside p.col) R :=
  A.submatrix Subtype.val Subtype.val

omit [CommRing R] in
/-- These four blocks are read from one and the same matrix. -/
theorem pivot_blocks (p : Pivot I J r) (A : Matrix I J R) :
    A.submatrix (first p.row) (first p.col) =
      fromBlocks (p.block A) (upperRight p A) (lowerLeft p A) (lowerRight p A) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- The higher minor equations persist in the ordered presentation. -/
theorem ordered_vanishes (h : p.Valid A) :
    Vanishes (fromBlocks (p.block A) (upperRight p A) (lowerLeft p A) (lowerRight p A)) (r + 1) := by
  rw [← pivot_blocks]
  exact fun i j => h.higher (first p.row ∘ i) (first p.col ∘ j)

/-- The Schur equation holds on this chart in the section ring itself. -/
theorem schur_equation (h : p.Valid A) :
    lowerRight p A - lowerLeft p A * (p.block A)⁻¹ * upperRight p A = 0 :=
  schur_zero _ _ _ _ h.unit (ordered_vanishes h)

/-- The same equation holds after arbitrary specialization of the chart. -/
theorem schur_equation_map (h : p.Valid A) {T : Type*} [CommRing T] (φ : R →+* T) :
    lowerRight p (A.map φ) - lowerLeft p (A.map φ) *
      ((p.block A).map φ)⁻¹ * upperRight p (A.map φ) = 0 :=
  schur_equation (h.map φ)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Invertible changes of rows and columns give the prescribed identity and
zero blocks. No field, reducedness or flatness hypothesis is needed. -/
theorem minor_normal_form (h : p.Valid A) :
    let U := rowOp (p.block A) (lowerLeft p A)
    let V := colOp (p.block A) (upperRight p A)
    IsUnit U ∧ IsUnit V ∧
      U * A.submatrix (first p.row) (first p.col) * V = fromBlocks 1 0 0 0 := by
  dsimp only
  rw [pivot_blocks]
  exact ⟨rowOp_unit _ _ h.unit,colOp_unit _ _,
    reduce_chart _ _ _ _ h.unit (ordered_vanishes h)⟩

end

end SHIGURE.MinimalScheme.HankelChart
