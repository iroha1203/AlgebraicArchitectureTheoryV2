import Formal.SHIGURE.Part6.OverwritePareto.Network.Laws
import Formal.SHIGURE.Part6.RepairObservation.Network.Coordinates
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Executable ordered matrices of (21.19) for Theorem 21.34

## Implementation notes

Use the supplied orders of the face rows, written columns and input
columns. They may vary with the selected set, and can be the identity
orders of the finite product index types. Sampling the generated linear
maps uses only single vectors and forward evaluation. The decoding maps
come from the same orders, including when there are no written columns.
-/

namespace SHIGURE.Ariadne.Overwrite
open Network
universe u i j
variable (R : Type u) [CommRing R] {I : Type i} {J : Type j}

section Orders
variable {E B : Type*} [LinearOrder B] (key : E ↪ B) (K : Finset E)

/-- Restrict a given ordering of names to any actual designation, such
as an element of a finite scope's powerset. The inverse returns the rank. -/
def names : Fin K.card ≃ ↥K :=
  letI := LinearOrder.lift' key key.injective
  (K.orderIsoOfFin rfl).toEquiv

/-- Enumeration keeps exactly the relative order of the supplied names. -/
theorem names_strictMono : StrictMono (fun i => key (names key K i).val) := by
  letI := LinearOrder.lift' key key.injective
  exact (K.orderIsoOfFin rfl).strictMono

/-- Executable scalar column order for a block of size `d` at each
written edge. Both zero dimensions and the empty subset are allowed. -/
def scalarOrder (d : ℕ) : Fin (K.card * d) ≃ ↥K × Fin d :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (names key K) (Equiv.refl _))

/-- Consecutive coordinates of each block refer to the same actual edge. -/
theorem scalarOrder_apply (d : ℕ) (i : Fin K.card) (j : Fin d) :
    scalarOrder key K d (finProdFinEquiv (i,j)) = (names key K i,j) := by
  rw [scalarOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end Orders

/-- Read all named components in a supplied scalar coordinate order. -/
def blockOrder {E ι : Type*} (o : J ≃ E × ι) :
    (E → ι → R) ≃ₗ[R] (J → R) :=
  (LinearEquiv.curry R R E ι).symm.trans (LinearEquiv.funCongrLeft R R o)

/-- The entry in each column is the corresponding original coefficient. -/
theorem blockOrder_apply {E ι : Type*} (o : J ≃ E × ι) (x : E → ι → R) (j : J) :
    blockOrder R o x j = x (o j).1 (o j).2 := rfl

/-- Return the numerical entry at a specified edge and component. -/
theorem blockOrder_symm_apply {E ι : Type*} (o : J ≃ E × ι) (x : J → R)
    (e : E) (d : ι) :
    (blockOrder R o).symm x e d = x (o.symm (e,d)) := rfl

variable {R} {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [DecidableEq J] (L : X →ₗ[R] Y) (c : X ≃ₗ[R] (J → R)) (r : Y ≃ₗ[R] (I → R))

/-- Evaluate at the ordered single vectors to build the numerical matrix. -/
def columns : Matrix I J R := sampleMatrix (fun z => r (L (c.symm z)))

/-- Reading one scalar entry of the compiled matrix evaluates the
ordered column on the corresponding standard vector. -/
theorem columns_apply (i : I) (j : J) :
    columns L c r i j = r (L (c.symm (Pi.single j 1))) i := by
  simp only [columns, sampleMatrix_apply, map_zero, Pi.zero_apply, sub_zero]

/-- Matrix multiplication is the original linear operator in the given orders. -/
theorem columns_mulVec [Fintype J] (a : J → R) :
    (columns L c r).mulVec a = r (L (c.symm a)) := by
  have h := sampleMatrix_mulVec (r.toLinearMap.comp (L.comp c.symm.toLinearMap)) 0 a
  simp only [add_zero] at h
  exact h

end SHIGURE.Ariadne.Overwrite

namespace SHIGURE.Ariadne.Network.Primitives
open Overwrite
universe u w t s r
variable {R : Type u} [CommRing R] {ι τ I J H : Type*}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R (τ → R) (ι → R) W) (K : Finset (Edge V))
  [DecidableEq J] [DecidableEq H] (c : J ≃ ↥K × ι) (p : H ≃ τ) (r : I ≃ W.F × ι)

/-- The matrix of replacement coefficients in the requested column order. -/
def matrixD : Matrix I J R :=
  columns (D.overwriteD K) (blockOrder R c) (blockOrder R r)

/-- The matrix of effective input coefficients in the requested column order. -/
def matrixB : Matrix I H R :=
  columns (D.overwriteB K) (LinearEquiv.funCongrLeft R R p) (blockOrder R r)

/-- The intercept with exactly the same row order as the two matrices. -/
def matrixBase : I → R := blockOrder R r (D.overwriteBase K)

/-- The ordered constant vector at a particular state coordinate of a face. -/
theorem matrixBase_apply (i : I) :
    D.matrixBase K r i = D.overwriteBase K (r i).1 (r i).2 :=
  blockOrder_apply R r _ i

/-- Evaluation of the left hand side of (21.20) in the supplied orders. -/
theorem matrixD_mulVec [Fintype J] (a : J → R) :
    (D.matrixD K c r).mulVec a = blockOrder R r (D.overwriteD K ((blockOrder R c).symm a)) :=
  columns_mulVec _ _ _ a

/-- Evaluation of the effective input action in the supplied orders. -/
theorem matrixB_mulVec [Fintype H] (v : H → R) :
    (D.matrixB K p r).mulVec v =
      blockOrder R r (D.overwriteB K ((LinearEquiv.funCongrLeft R R p).symm v)) :=
  columns_mulVec _ _ _ v

/-- Theorem 21.34, concrete equations. Every numerical solution decodes
to a physical replacement. Conversely the ordered coordinates of every
valid output satisfy the generated matrix equation. -/
theorem matrix_equation_iff [Fintype J] [Fintype H]
    (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))
    (a : J → R) (v : H → R) :
    D.Laws K ((blockOrder R c).symm a) ((LinearEquiv.funCongrLeft R R p).symm v) ↔
      (D.matrixD K c r).mulVec a = D.matrixBase K r + (D.matrixB K p r).mulVec v := by
  rw [D.laws_iff K align, D.matrixD_mulVec, D.matrixB_mulVec, matrixBase, ← map_add]
  exact (blockOrder R r).injective.eq_iff.symm

end SHIGURE.Ariadne.Network.Primitives
