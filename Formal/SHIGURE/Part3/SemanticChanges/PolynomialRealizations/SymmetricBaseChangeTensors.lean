import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Scalar extension of finite multilinear maps

The extension is constructed one slot at a time using the tensor universal
property. No freeness, projectivity, or flatness is used.
-/

universe u v w
noncomputable section
open scoped TensorProduct

namespace SHIGURE.PolynomialRealizations

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- Lift the target's scalar tower pointwise to multilinear maps for the tensor extension in
Proposition 7.9(4). -/
local instance multilinearScalarTower {ι : Type*} :
    IsScalarTower R S (MultilinearMap S (fun _ : ι => S ⊗[R] M) N) where
  smul_assoc r s f := MultilinearMap.ext fun x => smul_assoc r s (f x)

/-- Commutation of target scalars passes to multilinear maps by evaluation, enabling extension one
slot at a time in Proposition 7.9(4). -/
local instance multilinearScalarComm {ι : Type*} :
    SMulCommClass S R (MultilinearMap S (fun _ : ι => S ⊗[R] M) N) where
  smul_comm s r f := MultilinearMap.ext fun x => smul_comm s r (f x)

/-- Extend each of finitely many slots by the tensor universal property. -/
def scalarExtendMultilinearFin : (n : ℕ) →
    MultilinearMap R (fun _ : Fin n => M) N →ₗ[R]
      MultilinearMap S (fun _ : Fin n => S ⊗[R] M) N
  | 0 =>
    { toFun := fun f => MultilinearMap.constOfIsEmpty S _ (f 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | n + 1 =>
    ((multilinearCurryLeftEquiv S (fun _ : Fin (n + 1) => S ⊗[R] M) N).symm.toLinearMap.restrictScalars R).comp
      (((LinearMap.liftBaseChangeEquiv S).toLinearMap.restrictScalars R).comp
        ((LinearMap.compRight R (scalarExtendMultilinearFin n)).comp
          (multilinearCurryLeftEquiv R (fun _ : Fin (n + 1) => M) N).toLinearMap))

/-- Extension agrees with the original map on the original module generators. -/
@[simp] theorem scalarExtendMultilinearFin_one (n : ℕ)
    (f : MultilinearMap R (fun _ : Fin n => M) N) (x : Fin n → M) :
    scalarExtendMultilinearFin (S := S) n f (fun i => (1 : S) ⊗ₜ[R] x i) = f x := by
  induction n with
  | zero =>
    change f 0 = f x
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    change ((scalarExtendMultilinearFin n).comp f.curryLeft).liftBaseChange S
      ((1 : S) ⊗ₜ[R] x 0) (fun i => (1 : S) ⊗ₜ[R] x i.succ) = f x
    rw [LinearMap.liftBaseChange_one_tmul]
    change scalarExtendMultilinearFin n (f.curryLeft (x 0))
      (fun i => (1 : S) ⊗ₜ[R] x i.succ) = f x
    rw [ih]
    exact congrArg f (Fin.cons_self_tail x)

/-- Original pure tensors determine an extended multilinear map. -/
theorem scalarTensorMultilinearFin_ext (n : ℕ)
    {f g : MultilinearMap S (fun _ : Fin n => S ⊗[R] M) N}
    (h : ∀ x : Fin n → M,
      f (fun i => (1 : S) ⊗ₜ[R] x i) = g (fun i => (1 : S) ⊗ₜ[R] x i)) : f = g := by
  induction n with
  | zero =>
    apply MultilinearMap.ext
    intro x
    have hx : x = fun i => (1 : S) ⊗ₜ[R] (0 : M) := Subsingleton.elim _ _
    rw [hx]
    exact h 0
  | succ n ih =>
    apply (multilinearCurryLeftEquiv S (fun _ : Fin (n + 1) => S ⊗[R] M) N).injective
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    apply ih
    intro x
    have hs : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change f (Fin.cons (s ⊗ₜ[R] m) (fun i => (1 : S) ⊗ₜ[R] x i)) =
      g (Fin.cons (s ⊗ₜ[R] m) (fun i => (1 : S) ⊗ₜ[R] x i))
    rw [hs, f.cons_smul, g.cons_smul]
    apply congrArg (s • ·)
    have hc : (fun i : Fin (n + 1) =>
        (1 : S) ⊗ₜ[R] Fin.cons (α := fun _ : Fin (n + 1) => M) m x i) =
        Fin.cons (α := fun _ : Fin (n + 1) => S ⊗[R] M)
          ((1 : S) ⊗ₜ[R] m) (fun i : Fin n => (1 : S) ⊗ₜ[R] x i) := by
      funext i
      cases i using Fin.cases <;> rfl
    simpa only [hc] using h (Fin.cons m x)

/-- Scalar extension with the universe-compatible degree index. -/
def scalarExtendMultilinear (n : ℕ)
    (f : MultilinearMap R (fun _ : ULift.{u} (Fin n) => M) N) :
    MultilinearMap S (fun _ : ULift.{u} (Fin n) => S ⊗[R] M) N :=
  (scalarExtendMultilinearFin n (f.domDomCongr Equiv.ulift)).domDomCongr Equiv.ulift.symm

/-- Every original tuple has its original value after extension. -/
@[simp] theorem scalarExtendMultilinear_one (n : ℕ)
    (f : MultilinearMap R (fun _ : ULift.{u} (Fin n) => M) N)
    (x : ULift.{u} (Fin n) → M) :
    scalarExtendMultilinear (S := S) n f (fun i => (1 : S) ⊗ₜ[R] x i) = f x := by
  change scalarExtendMultilinearFin n (f.domDomCongr Equiv.ulift)
    (fun i => (1 : S) ⊗ₜ[R] x (ULift.up i)) = f x
  rw [scalarExtendMultilinearFin_one]
  rfl

/-- Readout on arbitrary tuples of pure tensors includes the product of scalars. -/
theorem scalarExtendMultilinear_tmul (n : ℕ)
    (f : MultilinearMap R (fun _ : ULift.{u} (Fin n) => M) N)
    (s : ULift.{u} (Fin n) → S) (x : ULift.{u} (Fin n) → M) :
    scalarExtendMultilinear n f (fun i => s i ⊗ₜ[R] x i) = (∏ i, s i) • f x := by
  have hs : (fun i => s i ⊗ₜ[R] x i) =
      (fun i => s i • ((1 : S) ⊗ₜ[R] x i)) := by
    funext i
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, MultilinearMap.map_smul_univ, scalarExtendMultilinear_one]

/-- Original tensor generators determine the universe-compatible multilinear map. -/
theorem scalarTensorMultilinear_ext (n : ℕ)
    {f g : MultilinearMap S (fun _ : ULift.{u} (Fin n) => S ⊗[R] M) N}
    (h : ∀ x : ULift.{u} (Fin n) → M,
      f (fun i => (1 : S) ⊗ₜ[R] x i) = g (fun i => (1 : S) ⊗ₜ[R] x i)) : f = g := by
  apply (MultilinearMap.domDomCongrEquiv Equiv.ulift).injective
  apply scalarTensorMultilinearFin_ext
  intro x
  exact h (fun i => x i.down)

end SHIGURE.PolynomialRealizations
