import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sigma.Order
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Finite coordinates for the product of affine solution sets

Proposition 20.26, coordinate assembly.

## Implementation notes

The supplied finite table order gives a computable enumeration of the
dependent sum of row indices, even for empty blocks. Sorting avoids a
noncomputable choice of an equivalence with a finite ordinal. To generate
a matrix of a linear computation we evaluate it on coordinate vectors.
The comparison with `LinearMap.toMatrix'` proves the action on all vectors.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith

universe r i
variable {R : Type r} {I : Type i} [Fintype I]

/-- Number of entries after concatenating finitely many vectors. -/
def size (n : I → ℕ) : ℕ := Fintype.card (Lex (Σ i, Fin (n i)))

variable [LinearOrder I] (n : I → ℕ)

/-- The ordered enumeration used throughout the block calculations. -/
def index : Fin (size n) ≃ (Σ i, Fin (n i)) :=
  (Fintype.orderIsoFinOfCardEq (Lex (Σ i, Fin (n i))) rfl).toEquiv.trans ofLex

/-- Convert a family into a single vector of finite length. -/
def pack (x : ∀ i, Fin (n i) → R) (k : Fin (size n)) : R :=
  x (index n k).1 (index n k).2

/-- Return the explicitly indexed block entries of a vector. -/
def unpack (x : Fin (size n) → R) (i : I) (j : Fin (n i)) : R :=
  x ((index n).symm ⟨i, j⟩)

/-- Coordinate reconstruction does not require a nonempty block. -/
theorem unpack_pack (x : ∀ i, Fin (n i) → R) : unpack n (pack n x) = x := by
  funext i j
  change (fun d : Σ i, Fin (n i) => x d.1 d.2) (index n ((index n).symm ⟨i, j⟩)) = x i j
  rw [Equiv.apply_symm_apply]

/-- All coordinates are preserved when returning to the flattened vector. -/
theorem pack_unpack (x : Fin (size n) → R) : pack n (unpack n x) = x := by
  funext k
  exact congrArg x ((index n).symm_apply_apply k)

/-- Equality of flattened rows is equality on every original block. -/
theorem pack_eq_iff {x y : ∀ i, Fin (n i) → R} : pack n x = pack n y ↔ ∀ i, x i = y i := by
  constructor
  · intro h
    have he := congrArg (unpack n) h
    rw [unpack_pack, unpack_pack] at he
    exact congrFun he
  · intro h
    exact congrArg _ (funext h)

/-- A stack vanishes exactly when all its blocks do. -/
theorem pack_zero_iff [Zero R] (x : ∀ i, Fin (n i) → R) :
    pack n x = 0 ↔ ∀ i, x i = 0 :=
  pack_eq_iff n (y := 0)

variable [CommRing R] {m k : ℕ}

/-- Matrix generation by sampling a computation on the coordinate columns. -/
def columnsOf (f : (Fin k → R) → Fin m → R) : Mat R m k :=
  Matrix.of fun i j => f (Pi.single j 1) i

/-- For a linear computation this sampling is the usual matrix in the
standard bases. -/
theorem columnsOf_eq (f : (Fin k → R) →ₗ[R] Fin m → R) :
    columnsOf f = LinearMap.toMatrix' f := rfl

/-- Apply the computed matrix, using linearity only in the proof of its action. -/
theorem columnsOf_mulVec (f : (Fin k → R) →ₗ[R] Fin m → R) (x : Fin k → R) :
    columnsOf f *ᵥ x = f x := by
  rw [columnsOf_eq, LinearMap.toMatrix'_mulVec]

/-- The block diagonal solution or observation matrix generated directly
from its individual blocks in Proposition 20.26. -/
def blocks {q : I → ℕ} (A : ∀ i, Mat R (q i) (n i)) : Mat R (size q) (size n) :=
  columnsOf fun x => pack q (fun i => A i *ᵥ unpack n x i)

/-- The action of the generated matrix on arbitrary parameter vectors
uses each local map only on the corresponding coordinates. -/
theorem blocks_mulVec {q : I → ℕ} (A : ∀ i, Mat R (q i) (n i)) (x : Fin (size n) → R) :
    blocks n A *ᵥ x = pack q (fun i => A i *ᵥ unpack n x i) := by
  let f : (Fin (size n) → R) →ₗ[R] (Fin (size q) → R) :=
    { toFun := fun z => pack q (fun i => A i *ᵥ unpack n z i)
      map_add' := fun z y =>
        congrArg (pack q) (funext fun i => Matrix.mulVec_add (A i) (unpack n z i) (unpack n y i))
      map_smul' := fun c z =>
        congrArg (pack q) (funext fun i => Matrix.mulVec_smul (A i) c (unpack n z i)) }
  exact columnsOf_mulVec f x

/-- The block diagonal matrix agrees with pointwise multiplication in
the original product of coordinate spaces. -/
theorem blocks_pack {q : I → ℕ} (A : ∀ i, Mat R (q i) (n i)) (x : ∀ i, Fin (n i) → R) :
    blocks n A *ᵥ pack n x = pack q (fun i => A i *ᵥ x i) := by
  rw [blocks_mulVec, unpack_pack]

end SHIGURE.LocalVisibility.Affine
