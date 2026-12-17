import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript

/-! # The three-cell differential on pure tensors in Section 12.4

Each script in Construction 11.2 transports the face values along its own
suffixes. The second tensor factor stays fixed throughout both scripts.
-/

namespace SHIGURE.AffineReduction
open TensorProduct Ariadne Quiver
universe u v w t r s
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) (K : Cells.{w,t,r,s} V)
  (N : Type*) [AddCommGroup N] [Module k N] {x y : V}

/-- The linear part on each edge in Section 12.4 acts on the first factor,
so `carry` has the same property along an arbitrary path. -/
theorem carry_pure (p : Path x y) (a : P.A x) (m : N) :
    (P.tensor N).carry p (a ⊗ₜ[k] m) = P.carry p a ⊗ₜ[k] m := by
  induction p with
  | nil => rfl
  | @cons y z p e ih => exact congrArg ((P.tensor N).ρ ⟨y, z, e⟩) ih

variable {p q : Path x y}

/-- Both orientations of a face in Construction 11.2 preserve the formula
for `weight` after tensoring the face values with a common coefficient. -/
theorem weight_pure (e : Step K.toFaces p q) (a : P.C2 K) (m : N) :
    (P.tensor N).weight K e (fun j => a j ⊗ₜ[k] m) = P.weight K e a ⊗ₜ[k] m := by
  cases e with
  | positive f l r => exact P.carry_pure N r (a f) m
  | negative f l r =>
    change -((P.tensor N).carry r (a f ⊗ₜ[k] m)) = (-(P.carry r (a f))) ⊗ₜ[k] m
    rw [P.carry_pure, TensorProduct.neg_tmul]

/-- Additivity in the first tensor factor extends the step formula to
the entire `replay` sum of Construction 11.2. -/
theorem replay_pure (l : Script K.toFaces p q) (a : P.C2 K) (m : N) :
    (P.tensor N).replay K l (fun j => a j ⊗ₜ[k] m) = P.replay K l a ⊗ₜ[k] m := by
  induction l with
  | nil =>
    change (0 : P.A y ⊗[k] N) = (0 : P.A y) ⊗ₜ[k] m
    rw [TensorProduct.zero_tmul]
  | cons l e ih =>
    change (P.tensor N).weight K e (fun j => a j ⊗ₜ[k] m) +
      (P.tensor N).replay K l (fun j => a j ⊗ₜ[k] m) =
        (P.weight K e a + P.replay K l a) ⊗ₜ[k] m
    rw [P.weight_pure, ih, TensorProduct.add_tmul]

/-- For the coefficient comparison of Section 12.4, subtracting the two
script sums commutes with tensoring by any element of the coefficient module. -/
theorem d2_pure (a : P.C2 K) (m : N) (i : K.G) :
    (P.tensor N).d2 K (fun j => a j ⊗ₜ[k] m) i = P.d2 K a i ⊗ₜ[k] m := by
  change (P.tensor N).replay K (K.upper i) (fun j => a j ⊗ₜ[k] m) -
    (P.tensor N).replay K (K.lower i) (fun j => a j ⊗ₜ[k] m) =
      (P.replay K (K.upper i) a - P.replay K (K.lower i) a) ⊗ₜ[k] m
  rw [P.replay_pure, P.replay_pure, TensorProduct.sub_tmul]

end Core
end SHIGURE.AffineReduction
