import Formal.SHIGURE.Part4.Ariadne.AffineBasisScript
import Formal.SHIGURE.Part4.Ariadne.AffineBasisFace

/-! # Primitive affine families of operations in Theorem 11.11

## Implementation notes

The ambient space P may be any module, in particular the specified
coordinate space. Both translations and face comparisons are mathlib
affine maps on P, with no point of the admissible locus required.
The invertible linear parts are given before evaluation.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

/-- At every ambient value the primitive reference operation is invertible. -/
def ref (e : Edge V) : A ≃ᵃ[k] A := shift k (d e v) * (M e).toAffineEquiv

/-- The reference operation of Theorem 11.11 in the order of the text. -/
theorem ref_apply (e : Edge V) (a : A) : ref M d v e a = M e a + d e v :=
  add_comm _ _

/-- All edge transports have the same linear part before and after evaluation. -/
theorem ref_linear (e : Edge V) : (ref M d v e).linear = M e := by
  apply LinearEquiv.ext
  intro a
  rfl

/-- Compute the linear part of each path without reading a translation. -/
def core (a : Path x y) : A ≃ₗ[k] A :=
  (word (fun e => (M e).toAffineEquiv) a).linear

/-- Appending a letter postcomposes the linear part. -/
theorem core_cons (a : Path x y) (e : y ⟶ z) :
    core M (a.cons e) = M ⟨y,z,e⟩ * core M a := rfl

/-- The same core is obtained from every actual path of reference operations. -/
theorem word_linear (a : Path x y) : (word (ref M d v) a).linear = core M a := by
  induction a with
  | nil => rfl
  | @cons y z a e h =>
    change (ref M d v ⟨y,z,e⟩).linear * (word (ref M d v) a).linear = _
    rw [ref_linear, h, core_cons]

end SHIGURE.Ariadne.AffineFamily
