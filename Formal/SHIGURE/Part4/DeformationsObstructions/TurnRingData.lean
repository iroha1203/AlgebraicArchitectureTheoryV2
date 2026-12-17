import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationData
import Mathlib.Algebra.Ring.Pi

/-! # Uniform observations on the intersection diagram of Section 12.4

## Implementation notes

A case split between the integers on a nonempty closed graph and the
zero ring on an empty one would require transporting ring elements along
each restriction. Instead, represent a scalar by a uniform function on
vertices. A nonempty closed graph has a vertex, and evaluation there
recovers the scalar. Restriction simply forgets components. The empty
graph has only the empty function, so both its observation ring and the
underlying set used for readings have a unique element.
-/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
variable {R : Type w} [CommRing R]

/-- A scalar on a nonempty graph, with zero ring on the empty graph.
For a closed region the presence of any cell guarantees a vertex. -/
def scalars (R : Type w) [CommRing R] (A : Set (V ⊕ E)) : Subring (Point A → R) where
  carrier := {f | Uniform f}
  zero_mem' _ _ := rfl
  one_mem' _ _ := rfl
  add_mem' h k i j := congrArg₂ (· + ·) (h i j) (k i j)
  mul_mem' h k i j := congrArg₂ (· * ·) (h i j) (k i j)
  neg_mem' h i j := congrArg Neg.neg (h i j)

/-- Write a single scalar on the entire region. -/
def write (A : Set (V ⊕ E)) : R →+* scalars R A where
  toFun a := ⟨fun _ => a,fun _ _ => rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- At a retained vertex, evaluation is a ring isomorphism. -/
def scalarAt (v : Point A) : scalars R A ≃+* R where
  toFun f := f.val v
  invFun := write A
  left_inv f := Subtype.ext (funext fun x => f.property v x)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- All vertices give the same evaluation. -/
theorem scalar_independent (v w : Point A) (f : scalars R A) :
    scalarAt v f = scalarAt w f := f.property v w

/-- Empty graphs give the zero ring. -/
theorem empty_scalars (R : Type w) [CommRing R] :
    Subsingleton (scalars R (∅ : Set (V ⊕ E))) :=
  ⟨fun _ _ => Subtype.ext (funext fun v => v.property.elim)⟩

end Graph
end SHIGURE.Rotation
