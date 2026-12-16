import Formal.SHIGURE.Part4.Ariadne.BlocksData

/-! # Component formulas for the internal and public supports in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Blocks
open Module
universe o u v w t m
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
variable {E : Type m} [AddCommGroup E] [Module k E]
  (p : E ≃ₗ[k] X × Z) (d : E →ₗ[k] V) (j : B →ₗ[k] E)
  (r : V) (h : ∀ b, d (j b) = 0)

/-- Separate the contributions to the face equation from both factors. -/
theorem sum_parts (x : X) (z : Z) :
    d (p.symm (x, 0)) + d (p.symm (0, z)) = d (p.symm (x, z)) := by
  rw [← map_add, ← map_add]
  simp

/-- The four maps are projections and restrictions of the two original differentials. -/
def ofSplit : System k X Z V B where
  D := d.comp (p.symm.toLinearMap.comp (LinearMap.inl k X Z))
  F := d.comp (p.symm.toLinearMap.comp (LinearMap.inr k X Z))
  a := (LinearMap.fst k X Z).comp (p.toLinearMap.comp j)
  c := (LinearMap.snd k X Z).comp (p.toLinearMap.comp j)
  r := r
  chain b := by
    refine (sum_parts p d (p (j b)).1 (p (j b)).2).trans ?_
    rw [Prod.mk.eta, LinearEquiv.symm_apply_apply, h]

/-- Evaluate the equation after combining the two support components. -/
theorem ofSplit_equation (x : X) (z : Z) :
    (ofSplit p d j r h).equation (x, z) = d (p.symm (x, z)) :=
  sum_parts p d x z

/-- The complete original vertex displacement can be read from its two projections. -/
theorem ofSplit_vertex (b : B) :
    ((ofSplit p d j r h).a b, (ofSplit p d j r h).c b) = p (j b) := rfl

end SHIGURE.Ariadne.Blocks
