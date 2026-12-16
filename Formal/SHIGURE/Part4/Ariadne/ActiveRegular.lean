import Formal.SHIGURE.Part4.Ariadne.ActiveData

/-! # Edge coordinates for the regular actions in Proposition 11.5a

## Implementation notes

Evaluate arbitrary operations at the origins before imposing any Laws.
This separates the derivation of the affine formula from the later face
equations. Starting with a cochain as the definition of an operation
would leave the classification of all equivariant maps open.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}

namespace ActionData
variable (R : Selection p q X)

/-- Read the value of each named operation at the origin of its source. -/
def read (op : ActiveOps R.A) : R.C1 := fun e => op e 0

/-- Translate the transport of (11.1) by the coordinate at the target. -/
def affine (h : R.C1) : ActiveOps R.A := fun e b => R.edgeRho e b + h e

/-- The primitive equivariance Law on regular carriers determines every value
from the image of zero, and the resulting formula suffices for equivariance. -/
theorem regular_equivariant_iff (op : ActiveOps R.A) :
    (regular (R := R) op).Equivariant ↔
      ∀ (e : Edge V) (b : R.A e.1), op e b = R.edgeRho e b + op e 0 := by
  constructor
  · intro hop e b
    have h := hop e b (0 : R.A e.1)
    change op e (b + 0) = R.edgeRho e b + op e 0 at h
    rw [add_zero] at h
    exact h
  · intro h e g b
    change R.A e.1 at b
    change op e (g + b) = R.edgeRho e g + op e b
    rw [h e (g + b), h e b, map_add, add_assoc]

/-- Reading the reconstructed operations recovers each chosen coordinate. -/
theorem read_affine (h : R.C1) : read R (affine R h) = h := by
  funext e
  change R.edgeRho e 0 + h e = h e
  rw [map_zero, zero_add]

/-- Every choice of edge coordinates gives equivariant operations. -/
theorem affine_equivariant (h : R.C1) :
    (regular (R := R) (affine R h)).Equivariant := by
  apply (regular_equivariant_iff R _).mpr
  intro e b
  change R.edgeRho e b + h e = R.edgeRho e b + read R (affine R h) e
  rw [read_affine]

/-- The equivariance Law alone lets us reconstruct the original operations. -/
theorem affine_read (op : ActiveOps R.A) (hop : (regular (R := R) op).Equivariant) :
    affine R (read R op) = op := by
  funext e b
  exact ((regular_equivariant_iff R op).mp hop e b).symm

/-- In Proposition 11.5a evaluation at zero classifies all equivariant
families of named edge operations on the regular carriers. -/
def regularEquiv : {op : ActiveOps R.A // (regular (R := R) op).Equivariant} ≃ R.C1 where
  toFun op := read R op.val
  invFun h := ⟨affine R h, affine_equivariant R h⟩
  left_inv op := Subtype.ext (affine_read R op.val op.property)
  right_inv := read_affine R

end ActionData
end SHIGURE.Ariadne
