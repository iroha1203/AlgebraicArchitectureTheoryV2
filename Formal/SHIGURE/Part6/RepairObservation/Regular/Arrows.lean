import Formal.SHIGURE.Part6.RepairObservation.Regular.Data

/-! # Changing all primitive coefficients in Setting 21.11

## Implementation notes

A linear functional is extended by specializing its row in the canonical
basis. This also handles states over the new ring that do not lift. A
probe retains its expression tree and its specified states. Specializing
an evaluation therefore refers to the same named primitive operation.
The homomorphism on state vectors is mathlib's `AddMonoidHom.compLeft`.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular
open Matrix Network
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R U I N A J : Type*} [CommRing R] [CommRing U] (φ : R →+* U)

/-- Compatibility of standard finite coordinates with coefficient changes. -/
theorem compLeft_single [DecidableEq A] (i : A) :
    φ.toAddMonoidHom.compLeft A (Pi.single i 1) = Pi.single i 1 := by
  funext j
  change φ ((Pi.single i 1 : A → R) j) = _
  simp [Pi.single_apply, apply_ite φ]

/-- Matrix evaluation on a vector of specialized coefficients. -/
theorem compLeft_mulVec [Fintype N] (M : Matrix A N R) (v : N → R) :
    φ.toAddMonoidHom.compLeft A (M *ᵥ v) = M.map φ *ᵥ φ.toAddMonoidHom.compLeft N v :=
  funext (φ.map_mulVec M v)

/-- Equivariant linear operators have entrywise specialized matrices.
Only agreement on the vectors from the original ring is needed. -/
theorem matrix_map [Fintype N] [DecidableEq N]
    (F : (N → R) →ₗ[R] (A → R)) (G : (N → U) →ₗ[U] (A → U))
    (h : ∀ v, φ.toAddMonoidHom.compLeft A (F v) = G (φ.toAddMonoidHom.compLeft N v)) :
    LinearMap.toMatrix' G = (LinearMap.toMatrix' F).map φ := by
  ext i j
  have hj := h (Pi.single j 1)
  rw [compLeft_single] at hj
  exact congrFun hj.symm i

variable [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]

/-- Specialize the one-row matrix of a functional. -/
def castRow (ℓ : (A → R) →ₗ[R] R) : (A → U) →ₗ[U] U :=
  (LinearMap.proj ()).comp
    ((LinearMap.toMatrix' (LinearMap.pi fun _ : Unit => ℓ)).map φ).mulVecLin

/-- The scalar obtained from the specified linear reading is preserved. -/
theorem castRow_apply (ℓ : (A → R) →ₗ[R] R) (a : A → R) :
    castRow φ ℓ (φ.toAddMonoidHom.compLeft A a) = φ (ℓ a) := by
  have h := compLeft_mulVec φ (LinearMap.toMatrix' (LinearMap.pi fun _ : Unit => ℓ)) a
  rw [LinearMap.toMatrix'_mulVec] at h
  exact congrFun h.symm ()

/-- Apply a coefficient change throughout a primitive evaluation. -/
def castProbe : Probe R (N → R) (A → R) K → Probe U (N → U) (A → U) K
  | .edge e a ℓ => .edge e (φ.toAddMonoidHom.compLeft A a) (castRow φ ℓ)
  | .face f a ℓ => .face f (φ.toAddMonoidHom.compLeft A a) (castRow φ ℓ)
  | .parameter ℓ => .parameter (castRow φ ℓ)
  | .add q q' => .add (castProbe q) (castProbe q')
  | .scale x q => .scale (φ x) (castProbe q)

namespace Data
variable (D : Data R I N A J K)

/-- Specialize primitive entries before forming any paths or equations. -/
def change : Data U I N A J K where
  forward e := (D.forward e).map φ
  backward e := (D.backward e).map φ
  left e := by rw [← Matrix.map_mul, D.left, Matrix.map_one _ (map_zero φ) (map_one φ)]
  right e := by rw [← Matrix.map_mul, D.right, Matrix.map_one _ (map_zero φ) (map_one φ)]
  t₀ := φ.toAddMonoidHom.compLeft A ∘ D.t₀
  T e := (D.T e).map φ
  c₀ := φ.toAddMonoidHom.compLeft A ∘ D.c₀
  C f := (D.C f).map φ
  known := D.known.map φ
  value := φ ∘ D.value
  probe := castProbe φ ∘ D.probe

end Data
end SHIGURE.Ariadne.Regular
