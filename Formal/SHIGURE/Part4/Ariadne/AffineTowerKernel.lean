import Formal.SHIGURE.Part4.Ariadne.AffineTowerData

/-! # The entire translation kernel of Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- The translation of an affine operation is its value at zero. -/
theorem evaluate (g : A ≃ᵃ[k] A) (x : A) : g x = g.linear x + g 0 := by
  simpa using g.map_vadd (0 : A) x

/-- The full linear kernel consists precisely of translations. -/
theorem linear_one (g : A ≃ᵃ[k] A) :
    g.linear = 1 ↔ g = shift k (g 0) := by
  constructor
  · intro h
    apply AffineEquiv.ext
    intro x
    rw [evaluate, h, shift_apply, add_comm]
    rfl
  · intro h
    rw [h, shift_linear]

/-- Recover a vector from the arrow at the original object. -/
def vector (a : Vertical (linear k A) (point k A)) : A :=
  (show A ≃ᵃ[k] A from arrow a) 0

/-- Evaluating a vertical translation at zero recovers its vector. -/
theorem vector_translate (x : A) : vector (translate k x) = x :=
  add_zero x

/-- Every vertical automorphism, including in dimension zero,
is reconstructed as translation by its value at zero. -/
theorem translate_vector (a : Vertical (linear k A) (point k A)) :
    translate k (vector a) = a := by
  apply arrow_injective
  exact ((linear_one (k := k) (A := A) (arrow a)).mp (map_arrow a)).symm

/-- Theorem 11.13. The projection kernel with categorical multiplication
is the original additive group in multiplicative notation. -/
def kernel (k : Type u) (A : Type v) [Field k] [AddCommGroup A] [Module k A] :
    Multiplicative A ≃* Vertical (linear k A) (point k A) where
  toFun x := translate k x.toAdd
  invFun a := Multiplicative.ofAdd (vector a)
  left_inv x := congrArg Multiplicative.ofAdd (vector_translate (k := k) x.toAdd)
  right_inv := translate_vector
  map_mul' x y := by
    apply arrow_injective
    exact AffineEquiv.constVAdd_add k A x.toAdd y.toAdd

/-- The commutativity assumption of Setting 11.1 follows from
the full-kernel calculation. -/
theorem comm (k : Type u) (A : Type v) [Field k] [AddCommGroup A] [Module k A] :
    IsMulCommutative (Vertical (linear k A) (point k A)) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  apply (kernel k A).symm.injective
  rw [map_mul, map_mul, mul_comm]

end SHIGURE.Ariadne.AffineTower
