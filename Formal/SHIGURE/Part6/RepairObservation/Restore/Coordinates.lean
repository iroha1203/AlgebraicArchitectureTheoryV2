import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Reading finite matrices for Section 21.2 and Proposition 21.9

## Implementation notes

A supplied linear equivalence to a function space gives both directions
of the coordinate conversion. This lets us sample each column by applying
the original map to one decoded unit vector. Choosing abstract bases from
finite dimensionality would fail to supply an effective decoder. A named
family of query rows keeps its own index type, including an empty family.
-/

namespace SHIGURE.Correction
open Matrix

variable {k X Y : Type*} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] {n t : ℕ} (a : X ≃ₗ[k] (Fin n → k))
  (c : Y ≃ₗ[k] (Fin t → k)) (f : X →ₗ[k] Y)

/-- The matrix of a map in two specified systems of finite coordinates.
This applies both to (21.1) and to the known-information map in §21.5. -/
def coordinateMatrix : Matrix (Fin t) (Fin n) k :=
  LinearMap.toMatrix' (c.toLinearMap.comp (f.comp a.symm.toLinearMap))

/-- Each column uses the inverse input coordinates on one basis vector. -/
theorem coordinateMatrix_apply (i : Fin t) (j : Fin n) :
    coordinateMatrix a c f i j = c (f (a.symm (Pi.single j 1))) i := rfl

/-- The matrix acts on any vector by decoding, applying the original map
and encoding the result. -/
theorem coordinateMatrix_mulVec (x : Fin n → k) :
    coordinateMatrix a c f *ᵥ x = c (f (a.symm x)) :=
  LinearMap.toMatrix'_mulVec _ _

/-- Evaluating the matrix on an original point recovers its exact output. -/
theorem coordinateMatrix_encode (x : X) :
    coordinateMatrix a c f *ᵥ a x = c (f x) := by
  rw [coordinateMatrix_mulVec, a.symm_apply_apply]

/-- The known rows in Proposition 21.9 test exactly the original fiber.
No assumption of consistency is needed. -/
theorem coordinateMatrix_eq_iff (x : Fin n → k) (s : Y) :
    coordinateMatrix a c f *ᵥ x = c s ↔ f (a.symm x) = s := by
  rw [coordinateMatrix_mulVec, c.injective.eq_iff]

/-- A functional kills the matrix image exactly when its pullback
kills the original map, in all finite coordinates. -/
theorem coordinateMatrix_kills (ψ : (Fin t → k) →ₗ[k] k) :
    ψ.comp (coordinateMatrix a c f).mulVecLin = 0 ↔
      (ψ.comp c.toLinearMap).comp f = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun h (a x)
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, coordinateMatrix_encode] at hx
    exact hx
  · intro h
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, coordinateMatrix_mulVec]
    exact LinearMap.congr_fun h (a.symm x)

variable {J : Type*} (query : J → X →ₗ[k] k)

/-- All permitted question rows, retaining the original names. -/
def coordinateRows : Matrix J (Fin n) k :=
  LinearMap.toMatrix' ((LinearMap.pi query).comp a.symm.toLinearMap)

/-- A coefficient of a question is obtained by a single evaluation. -/
theorem coordinateRows_apply (j : J) (i : Fin n) :
    coordinateRows a query j i = query j (a.symm (Pi.single i 1)) := rfl

/-- Evaluating the finite rows yields the replies of the original input. -/
theorem coordinateRows_mulVec (x : Fin n → k) (j : J) :
    (coordinateRows a query *ᵥ x) j = query j (a.symm x) :=
  congrFun (LinearMap.toMatrix'_mulVec ((LinearMap.pi query).comp a.symm.toLinearMap) x) j

/-- The selected replies agree pointwise, without querying unused labels. -/
theorem coordinateRows_matches (x : X) (S : Finset J) (y : J → k) :
    (∀ j ∈ S, (coordinateRows a query *ᵥ a x) j = y j) ↔
      ∀ j ∈ S, query j x = y j := by
  simp only [coordinateRows_mulVec, a.symm_apply_apply]

end SHIGURE.Correction
