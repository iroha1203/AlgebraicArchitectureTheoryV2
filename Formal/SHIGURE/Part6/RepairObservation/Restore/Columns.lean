import Formal.SHIGURE.Part6.RepairObservation.Network.Coordinates
import Formal.SHIGURE.Part4.Ariadne.AffineTowerKernel
import Mathlib.Data.List.OfFn

/-! # Full coordinate tables from affine edge evaluations

Proposition 21.9(4), applied to (21.2).

## Implementation notes

Over an infinite field a list of all state values is generally infinite.
An affine operation instead has a finite table of columns, beginning
with its translation. Sampling the given evaluator on the origin and
the unit vectors supplies these columns. Reconstruction uses the
matrix action of Construction 21.1 on an arbitrary state.
-/

namespace SHIGURE.Ariadne.Network
open Matrix

variable {k : Type*} [Field k] {d : ℕ}

/-- Record the translation followed by the linear columns of the
operation under evaluation. Each output column is fully enumerated. -/
def affineColumns (f : (Fin d → k) → Fin d → k) (j : Fin (d + 1)) : List k :=
  Fin.cases (List.ofFn (f 0)) (fun i => List.ofFn fun r => sampleMatrix f r i) j

/-- The first column requires the value of the operation at zero. -/
theorem affineColumns_zero (f : (Fin d → k) → Fin d → k) :
    affineColumns f 0 = List.ofFn (f 0) := rfl

/-- The remaining columns are differences of actual evaluations. -/
theorem affineColumns_succ (f : (Fin d → k) → Fin d → k) (j : Fin d) :
    affineColumns f j.succ = List.ofFn (f (Pi.single j 1) - f 0) := rfl

/-- Column equality recovers the translation and the entire sampled matrix. -/
theorem affineColumns_eq {f g : (Fin d → k) → Fin d → k}
    (h : affineColumns f = affineColumns g) :
    f 0 = g 0 ∧ sampleMatrix f = sampleMatrix g := by
  refine ⟨List.ofFn_injective (congrFun h 0), ?_⟩
  ext i j
  exact congrFun (List.ofFn_injective (congrFun h j.succ)) i

/-- Evaluate the matrix and translation read from an actual affine edge
at every possible state. No inverse of the sampled matrix is required. -/
theorem evaluate_columns (f : (Fin d → k) ≃ᵃ[k] (Fin d → k)) (a : Fin d → k) :
    sampleMatrix f *ᵥ a + f 0 = f a := by
  have form : (⇑f) = fun x => f.linear.toLinearMap x + f 0 :=
    funext (AffineTower.evaluate f)
  have hm : sampleMatrix f *ᵥ a = f.linear a := by
    rw [form]
    exact sampleMatrix_mulVec f.linear.toLinearMap (f 0) a
  rw [hm]
  exact (AffineTower.evaluate f a).symm

/-- For the original affine tower these concrete coordinates are complete. -/
theorem affineColumns_injective :
    Function.Injective (fun f : (Fin d → k) ≃ᵃ[k] (Fin d → k) => affineColumns f) := by
  intro f g h
  obtain ⟨base, linear⟩ := affineColumns_eq h
  apply AffineEquiv.ext
  intro a
  rw [← evaluate_columns f a, ← evaluate_columns g a, base, linear]

variable {I : Type*} {N : ℕ} (order : Fin N ≃ I) (h : I → Fin d → k)
  (base : I → (Fin d → k) → Fin d → k)

/-- With the numerical corrections supplied, evaluate the actual
reference operations to write all columns of the repaired arrows. -/
def affineTable : List (List (List k)) :=
  List.ofFn fun i => List.ofFn (affineColumns fun x => h (order i) + base (order i) x)

/-- The table has an entry for every given operation. -/
theorem affineTable_length : (affineTable order h base).length = N := List.length_ofFn

/-- Each row records the full affine operation on its own reference edge. -/
theorem affineTable_get (i : Fin N) :
    (affineTable order h base).get ⟨i.val, by rw [affineTable_length]; exact i.isLt⟩ =
      List.ofFn (affineColumns fun x => h (order i) + base (order i) x) := by
  unfold affineTable
  rw [List.get_ofFn]
  rfl

/-- Equality of tables at a common correction forces equality of the
base translations, using only the first column. -/
theorem affineTable_origin {other : I → (Fin d → k) → Fin d → k}
    (eq : affineTable order h base = affineTable order h other) (i : I) :
    base i 0 = other i 0 := by
  obtain ⟨j, rfl⟩ := order.surjective i
  have row := List.ofFn_injective (congrFun (List.ofFn_injective eq) j)
  exact add_left_cancel (affineColumns_eq row).1

end SHIGURE.Ariadne.Network
