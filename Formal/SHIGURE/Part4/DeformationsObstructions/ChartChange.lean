import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript

/-! # Changes of coefficients for the cells in Section 12.4

## Implementation notes

Transport only uses the additive diagrams. Asking for a common
algebra structure would exclude the comparison between a scalar
extension and a coefficient module. The edge condition is checked
on elementary tensors for each concrete comparison.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
universe a b r s
variable {k : Type u} [CommRing k] {T : Type a} [CommRing T]
  {V : Type w} [Quiver.{t} V]
namespace Core

/-- A comparison of the underlying additive diagrams. The two actions
of scalars can differ, as for evaluation of a polynomial. -/
structure Change (P : Core.{u,v,w,t} k V) (Q : Core.{a,b,w,t} T V) where
  /-- The map on each vertex. -/
  atVertex : ∀ x, P.A x →+ Q.A x
  /-- It intertwines the linear parts of all edges. -/
  natural : ∀ e z, atVertex e.2.1 (P.ρ e z) = Q.ρ e (atVertex e.1 z)

variable {P : Core.{u,v,w,t} k V} {Q : Core.{a,b,w,t} T V}
  {x y : V} (F : Change P Q) (K : Cells.{w,t,r,s} V)
namespace Change

/-- Apply the comparison to each edge translation. -/
def edges (h : P.Values) : Q.Values := fun e => F.atVertex _ (h e)

/-- Apply the comparison to each face translation. -/
def faces (c : P.C2 K) : Q.C2 K := fun i => F.atVertex _ (c i)

/-- The comparison intertwines the core along every path. -/
theorem carry (p : Path x y) (z : P.A x) :
    F.atVertex y (P.carry p z) = Q.carry p (F.atVertex x z) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [Core.carry,Core.carry,LinearEquiv.trans_apply,LinearEquiv.trans_apply,F.natural ⟨_,_,e⟩]
    exact congrArg (Q.ρ ⟨_,_,e⟩) ih

/-- Reduction of scalars gives a comparison. -/
def ofLinear (P : Core.{u,v,w,t} k V)
    {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
    (f : B →ₗ[k] R) : Change (P.extend B) (P.extend R) where
  atVertex x := (f.rTensor (P.A x)).toAddMonoidHom
  natural e z := by
    change f.rTensor _ (((P.ρ e).baseChange k B _ _) z) =
      ((P.ρ e).baseChange k R _ _) (f.rTensor _ z)
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rw [LinearEquiv.baseChange_tmul,LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul,LinearEquiv.baseChange_tmul]

end Change
end Core

end SHIGURE.AffineReduction
