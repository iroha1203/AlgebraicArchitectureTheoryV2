import Formal.SHIGURE.Part6.RepairObservation.Effective.Decision
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm

/-! # Projecting integer kernel columns before a test

Theorem 21.25, the two scans on the input lattice.

## Implementation notes

A matrix over finite ordinals is a function. Evaluating a product
of several such matrices can recompute the same entry for each
access. Store the system entries in vectors, take each free column
of the computed change of coordinates directly, and retain only its
input parameters. The proof below identifies this scan, including
its first failing column, with the original one.

Pass a vector to the test before treating it as a function. This
keeps projection outside the individual coordinate lookups. To
recover a representative, use the very same consistency test and
fixed entries of Lemma 21.24, skipping the columns of the change
of basis that have zero coefficient.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith LocalVisibility.Affine
universe j

/-- Read from an already computed vector. -/
private def readVector {n : ℕ} (v : Vector ℤ n) (i : Fin n) : ℤ := v[i]

/-- For the stored directions in Theorem 21.25, reading back preserves
all integer coordinates, also when the index type is empty. -/
private theorem readVector_ofFn {n : ℕ} (v : Fin n → ℤ) : readVector (Vector.ofFn v) = v := by
  funext i
  simp [readVector]

/-- Read the stored rows of the simultaneous equations. -/
private def entries {l m : ℕ} (rows : Vector (Vector ℤ m) l) : Mat ℤ l m :=
  Matrix.of fun i j => rows[i][j]

/-- In Theorem 21.25 storing the equations preserves the entire matrix
passed to the elimination algorithm of Lemma 21.24. -/
private theorem entries_eq {l m : ℕ} (A : Mat ℤ l m) :
    entries (Vector.ofFn fun i => Vector.ofFn (A i)) = A := by
  ext i j
  simp [entries]

/-- At free coordinates the chosen parameter is zero. Skip those columns. -/
private def applyNonzero {l m : ℕ} (V : Mat ℤ l m) (y : Fin m → ℤ) (i : Fin l) : ℤ :=
  ∑ j, if y j = 0 then 0 else V i j * y j

/-- For the representative in Theorem 21.25, omitting a zero term
preserves the change of coordinates of Lemma 21.24, independently
of which coordinates are free. -/
private theorem applyNonzero_eq {l m : ℕ} (V : Mat ℤ l m) (y : Fin m → ℤ) :
    applyNonzero V y = V *ᵥ y := by
  funext i
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : y j = 0 <;> simp [e]

/-- Set all the free parameters to zero after the original solvability test. -/
private def solveParticular {l m : ℕ} {A : Mat ℤ l m}
    (t : Form integerStrategy.toArithmetic A) (c : Fin l → ℤ) : Option (Fin m → ℤ) :=
  letI := t.decideConsistent c
  if t.Consistent c then
    let y := Vector.ofFn (assemble t.diag.cols (t.fixed c) 0)
    some (readVector (Vector.ofFn (applyNonzero t.change.right.val (readVector y))))
  else none

/-- Solve once and store the solution coordinates for later projections. -/
def solveStored {l m : ℕ} (A : Mat ℤ l m) (b : Fin l → ℤ) : Option (Fin m → ℤ) :=
  let rows := Vector.ofFn fun i => Vector.ofFn (A i)
  solveParticular (integerForm (entries rows)) (readVector (Vector.ofFn b))

/-- Storage preserves failure and every coordinate of a successful solution. -/
theorem solveStored_eq {l m : ℕ} (A : Mat ℤ l m) (b : Fin l → ℤ) :
    solveStored A b = (integerForm A).solve b := by
  rw [solveStored, entries_eq, readVector_ofFn]
  simp only [solveParticular, readVector_ofFn, applyNonzero_eq]
  rfl

variable {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data ℤ n p q k) (O : Rows ℤ J n) (S : Finset J)

/-- Read the input parameters of one free column, then apply the original generators. -/
private def projectFree {l : ℕ} (A : Mat ℤ l (k + l))
    (i : Fin (k + l - (integerForm A).diag.rank)) : Vector ℤ n :=
  let t := integerForm A
  let v := t.change.right.val.col (trailing t.diag.cols i)
  let x : Vector ℤ k := Vector.ofFn (headRows v)
  Vector.ofFn (P.T *ᵥ readVector x)

/-- In the lattice test of Theorem 21.25 the auxiliary variables disappear
under projection. Each retained column is the corresponding direction
computed by the general test, in the same order. -/
private theorem projectFree_eq (i) :
    readVector (P.projectFree (P.system O S) i) = (P.generators integerStrategy O S).col i := by
  let t := integerForm (P.system O S)
  have h : t.kernelMatrix.col i = t.change.right.val.col (trailing t.diag.cols i) :=
    funext fun j => t.kernelMatrix_apply j i
  rw [projectFree, readVector_ofFn, readVector_ofFn]
  change P.T *ᵥ headRows (t.change.right.val.col (trailing t.diag.cols i)) =
    P.project S.card *ᵥ (t.kernelMatrix.col i)
  rw [P.project_mulVec, h]

variable (W : Submodule ℤ (Fin n → ℤ)) (test : ∀ u, Decidable (u ∈ W))

/-- Test the directions in the order of the free coordinates.
The map from stored vectors to input directions is applied after
computing each vector, so a test can read all its entries. -/
private def firstOutside {m : ℕ} {X : Type} (v : Fin m → X) (f : X → Fin n → ℤ) :
    Option (Fin n → ℤ) :=
  match @scan _ (fun i => f (v i) ∈ W) (fun i => test (f (v i))) with
  | .inl _ => none
  | .inr i => some (f (v i.val))

/-- Scan projected columns without multiplying by a matrix of coordinate vectors. -/
def scanColumns : Option (Fin n → ℤ) :=
  let rows := Vector.ofFn fun i => Vector.ofFn (P.system O S i)
  let v := P.projectFree (entries rows)
  firstOutside W test v readVector

/-- The computed result is exactly the first failure of the original generator test. -/
theorem scanColumns_eq :
    P.scanColumns O S W test = P.failure integerStrategy O S W test := by
  rw [scanColumns, entries_eq]
  have e : readVector ∘ P.projectFree (P.system O S) =
      (P.generators integerStrategy O S).col := funext (P.projectFree_eq O S)
  trans firstOutside W test (readVector ∘ P.projectFree (P.system O S)) id
  · unfold firstOutside
    split <;> rename_i h <;> erw [h]
    rfl
  rw [e]
  -- The exact index is needed here. Membership and failure alone do not determine it.
  rw [failure.eq_def]
  unfold firstOutside
  split <;> rename_i h <;> erw [h]
  rfl

end SHIGURE.Correction.Effective.Data
