import Formal.SHIGURE.Part7.FiniteDetermination.RepairAlgorithm

/-! # Storing the kernel bases used by Theorem 23.2

## Implementation notes

The elimination of the vertex action reads entries of a kernel basis of
the joint matrix. A matrix given by a function can recompute an entire
product for each such entry. Store intermediate column changes and free
columns as vectors of rows, including the smaller matrix at each pivot.
The permutation of the columns matters because the actual output contains
coordinates and their inverse. We therefore use the pivot choice of Part 6
and prove equality of the full output of both algorithms, including the
failure row. Neither algorithm enumerates elements of the field.
-/

namespace SHIGURE.RepairMatrices

open Matrix Smith

universe u
variable {K : Type u} {l n m : ℕ}

/-- Read a matrix from rows of fixed length. -/
private def fromRows (a : Vector (Vector K n) l) : Mat K l n :=
  Matrix.of fun i j => a[i][j]

/-- Compute all entries of a finite matrix before reusing it in another product. -/
private def stored (M : Mat K l n) : Vector (Vector K n) l :=
  Vector.ofFn fun i => Vector.ofFn (M i)

/-- Reading the stored rows gives exactly the original matrix. -/
private theorem stored_eq (M : Mat K l n) : fromRows (stored M) = M := by
  ext i j
  simp [stored, fromRows]

variable [Field K] [DecidableEq K]

/-- Store the right change of basis during the pivot recursion of Part 6.
Only the right change contributes to the homogeneous solution directions.
The recursion drops one row and one column at every nonzero pivot. -/
private def savedRight (D : Strategy K) :
    ∀ {m n} (_ : Mat K m n), Vector (Vector K n) n
  | 0, _, _ => stored 1
  | _+1, 0, _ => stored 1
  | _+1, _+1, A =>
    match scanBlock (fun i j => A i j = 0) with
    | .inl _ => stored 1
    | .inr x =>
      let r := D.toArithmetic.start A x.val.1 x.val.2 x.property
      let s := D.isolate r.mat r.spec
      let U := stored r.change.right.val
      let V := stored s.change.right.val
      let W := savedRight D (fromRows (stored s.rest))
      let UV := stored (fromRows U * fromRows V)
      stored (fromRows UV * border 1 (fromRows W))

/-- Storing intermediate matrices preserves the exact order of elementary
operations, including on a rectangular matrix with an empty axis. -/
private theorem savedRight_eq (D : Strategy K) :
    ∀ {m n} (A : Mat K m n), fromRows (savedRight D A) = (D.reduce A).change.right.val
  | 0, _, _ => by rw [savedRight, Strategy.reduce.eq_1, stored_eq]; rfl
  | _+1, 0, _ => by rw [savedRight, Strategy.reduce.eq_2, stored_eq]; rfl
  | _+1, _+1, A => by
    rw [savedRight, Strategy.reduce.eq_3]
    cases scanBlock (fun i j => A i j = 0) with
    | inl _ => rw [stored_eq]; rfl
    | inr x =>
      let r := D.toArithmetic.start A x.val.1 x.val.2 x.property
      let s := D.isolate r.mat r.spec
      simp only [stored_eq]
      rw [savedRight_eq D s.rest]
      rfl

/-- Store precisely the columns that remain free after the field pivots. -/
private def freeColumns (A : Mat K m n) : Vector (Vector K (nullity A)) n :=
  let f := fieldForm A
  let W := savedRight (fieldStrategy K) A
  stored (Matrix.of fun i j => fromRows W i (trailing f.diag.cols j))

/-- The stored columns are the same basis used to decode corrections. -/
private theorem freeColumns_eq (A : Mat K m n) : fromRows (freeColumns A) = directions A := by
  simp only [freeColumns, stored_eq, savedRight_eq]
  ext i j
  exact ((fieldForm A).kernelMatrix_apply i j).symm

namespace System

variable {v f e d : ℕ} (S : System K v f e d m)

/-- Split the joint kernel at the vertex coordinates. Compute the kernel of
the effect on actual corrections once and use it also for the stabilizer. -/
private def assembleStored (x₀ : Fin d → K) (J : Mat K (v + d) S.labelCount) :
    Tables K v d :=
  let V : Mat K v S.labelCount := Matrix.of fun i => J (Fin.castAdd d i)
  let A : Mat K d S.labelCount := Matrix.of fun i => J (Fin.natAdd v i)
  let Z := freeColumns A
  let C := freeColumns S.D
  let B := stored (V * fromRows Z)
  { origin := x₀
    free := nullity S.D
    labels := S.labelCount
    autos := nullity A
    columns := fromRows C
    read := readFree S.D
    vertices := V
    effect := A
    stabilizers := fromRows B
    autoParameters := fromRows Z }

/-- With the computed joint basis all entries agree with the original table. -/
private theorem assembleStored_eq (x₀ : Fin d → K) :
    S.assembleStored x₀ (directions S.joint) = S.table x₀ := by
  simp only [assembleStored, stored_eq, freeColumns_eq]
  rfl

/-- Execute Theorem 23.2 using stored kernel bases. On the failure branch
the same dual row is returned without computing the joint kernel. -/
def runStored (r : Fin m → K) : Tables K v d ⊕ (Fin m → K) :=
  (eliminate S.D r).map (fun x₀ =>
    let J := freeColumns S.joint
    S.assembleStored x₀ (fromRows J)) id

/-- Reuse every correctness and decoding theorem for the stored implementation.
Equality includes the particular solution, basis order and coordinate maps. -/
theorem runStored_eq (r : Fin m → K) : S.runStored r = S.run r := by
  simp only [runStored, freeColumns_eq, assembleStored_eq]
  rfl

end System

end SHIGURE.RepairMatrices
