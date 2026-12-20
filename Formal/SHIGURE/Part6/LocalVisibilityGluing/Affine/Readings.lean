import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Data
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Selection

/-! # Building selected public matrices

Setting 20.24 for the input of Proposition 20.26.

## Implementation notes

A candidate specifies local and shared rows. Zero rows are allowed on
all unrelated patches and overlaps. A shared reading is appended twice,
through the original restrictions at both endpoints. This rule is built
into the generated local matrix. The initial public data are unchanged.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith
universe r i d j
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d} {J : Type j}

/-- Initial and optional rows for the fixed local systems. A single local
or shared reading is represented by zero rows on every other block. -/
@[ext]
structure Menu (D : Data R I E) (J : Type j) where
  /-- Number of initial public values at each patch. -/
  b₀ : I → ℕ
  /-- Number of initial shared public values at each overlap. -/
  q₀ : E → ℕ
  /-- Initial local public matrices. -/
  initialLocal : ∀ i, Mat R (b₀ i) (D.n i)
  /-- Initial shared public matrices. -/
  initialShared : ∀ d, Mat R (q₀ d) (D.w d)
  /-- Local row counts for the additions before appending shared readings. -/
  b : J → I → ℕ
  /-- Shared row counts for the additions. -/
  q : J → E → ℕ
  /-- Local additions specified independently of any shared additions. -/
  extraLocal : ∀ j i, Mat R (b j i) (D.n i)
  /-- Shared additions to be read at both endpoints. -/
  extraShared : ∀ j d, Mat R (q j d) (D.w d)

namespace Menu

variable {D : Data R I E} (M : Menu D J) [DecidableEq I]
variable [Fintype E] [LinearOrder E]

/-- Each shared addition is evaluated using the first restriction on
the corresponding first patch and vanishes elsewhere. -/
def firstRows (j : J) (i : I) (d : E) : Mat R (M.q j d) (D.n i) :=
  place (k := D.n) (l := D.left d) (M.extraShared j d * D.first d) i

/-- The same shared addition is also evaluated on the second patch. -/
def secondRows (j : J) (i : I) (d : E) : Mat R (M.q j d) (D.n i) :=
  place (k := D.n) (l := D.right d) (M.extraShared j d * D.second d) i

/-- The total dimension added at a patch, with zero padding. -/
def addDim (j : J) (i : I) : ℕ := M.b j i + (size (M.q j) + size (M.q j))

/-- A candidate's full local contribution, including endpoint copies. -/
def addLocal (j : J) (i : I) : Mat R (M.addDim j i) (D.n i) :=
  appendRows (M.extraLocal j i) (appendRows (stackRows (M.q j) (M.firstRows j i))
    (stackRows (M.q j) (M.secondRows j i)))

/-- The added local contribution compares the original local reading and
the endpoint copies of every shared reading. -/
theorem addLocal_eq_iff (j : J) (i : I) (x y : Fin (D.n i) → R) :
    M.addLocal j i *ᵥ x = M.addLocal j i *ᵥ y ↔
      M.extraLocal j i *ᵥ x = M.extraLocal j i *ᵥ y ∧
        (∀ d, M.firstRows j i d *ᵥ x = M.firstRows j i d *ᵥ y) ∧
        (∀ d, M.secondRows j i d *ᵥ x = M.secondRows j i d *ᵥ y) := by
  unfold addLocal addDim
  simp only [appendRows_mulVec, append_eq_iff, stackRows_eq_iff]

variable [Fintype J] [LinearOrder J] (s : Finset J)

/-- The local matrix `Rᵢᴶ` for an arbitrary selection of the optional readings. -/
def localMatrix (i : I) :
    Mat R (M.b₀ i + size (fun j => M.addDim j i)) (D.n i) :=
  augment (M.initialLocal i) (fun j => M.addLocal j i) s

/-- The shared matrix on one overlap for the same selection. -/
def sharedMatrix (d : E) :
    Mat R (M.q₀ d + size (fun j => M.q j d)) (D.w d) :=
  augment (M.initialShared d) (fun j => M.extraShared j d) s

/-- The computed local matrix compares exactly the initial and selected
local observations in Setting 20.24. -/
theorem local_eq_iff (i : I) (x y : D.X i) :
    D.r (M.localMatrix s) i x = D.r (M.localMatrix s) i y ↔
      D.r M.initialLocal i x = D.r M.initialLocal i y ∧
        ∀ j ∈ s, D.r (M.addLocal j) i x = D.r (M.addLocal j) i y :=
  augment_eq_iff _ (fun j => M.addLocal j i) s x.val y.val

omit [DecidableEq I] [Fintype E] [LinearOrder E] in
/-- The computed shared matrix compares exactly the initial and selected
shared observations in Setting 20.24. -/
theorem shared_eq_iff (d : E) (x y : Fin (D.w d) → R) :
    D.u (M.sharedMatrix s) d x = D.u (M.sharedMatrix s) d y ↔
      D.u M.initialShared d x = D.u M.initialShared d y ∧
        ∀ j ∈ s, D.u (M.extraShared j) d x = D.u (M.extraShared j) d y :=
  augment_eq_iff _ (fun j => M.extraShared j d) s x y

end Menu
end SHIGURE.LocalVisibility.Affine
