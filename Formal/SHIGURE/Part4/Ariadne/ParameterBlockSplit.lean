import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Formal.SHIGURE.Part4.Ariadne.BlocksSplit
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberData

/-! # Specializing the four blocks of Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
universe u i
variable {k : Type u} [Field k] {P : Type i} [AddCommGroup P] [Module k P] (v : P)

open Blocks Symbolic
universe l m n o q
variable {X : Type l} {Z : Type m} {Y : Type n} {B : Type o} {E : Type q}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  [AddCommGroup E] [Module k E]

/-- Splitting the same two differentials and evaluating the affine
term commute. The resulting equality retains all four linear maps. -/
theorem specialize_split (p q : E ≃ₗ[k] X × Z) (f g : E →ₗ[k] Y) (a b : B →ₗ[k] E)
    (r : P →ᵃ[k] Y) (y : Y) (hf : ∀ x, f (a x) = 0) (hg : ∀ x, g (b x) = 0)
    (ep : p = q) (ef : f = g) (ea : a = b) (ey : r v = y) :
    atValue (ofSplit p f a (r 0) hf) r.linear v = ofSplit q g b y hg := by
  subst q g b y
  refine atValue_eq _ _ _ _ rfl rfl rfl rfl ?_
  change r 0 + r.linear v = r v
  rw [add_comm]
  exact (r.map_vadd (0 : P) v).symm.trans (congrArg r (add_zero v))

end SHIGURE.Ariadne.AffineFamily
