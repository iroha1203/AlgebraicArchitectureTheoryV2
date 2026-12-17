import Formal.SHIGURE.Part4.Ariadne.ListingObjects
import Mathlib.Data.Fintype.Sets

/-! # Populating one chart of the strict enumeration in Theorem 11.7 -/

namespace SHIGURE.Ariadne.StrictList
open Blocks Effective
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (s : Blocks.Section A.D) [DecidableEq k]
variable [Fintype X] [Fintype Z]
  (cols : List X) (rows : List (Y →ₗ[k] k))

/-- Step 5. Turn every accepted array into a public and internal
point for a given section. Membership of each array is certified
by the spanning columns and separating rows of its bases. -/
def points (span : Submodule.span k {x | x ∈ cols} = ⊤)
    (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y') :
    ↥(Listing.reduced A (prepare A cols rows) rows) ≃ Fiber.Object A s where
  toFun p :=
    let h := (Listing.mem_reduced A cols rows span sep p.val).mp p.property
    ⟨⟨⟨p.val.1, h.1⟩, ⟨p.val.2, h.2⟩⟩⟩
  invFun p := ⟨pair A p.point, (Listing.mem_reduced A cols rows span sep _).mpr
    ⟨p.point.1.property, p.point.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 5. Enumerate the objects of (11.9) using the reduced test,
without choosing a point of the affine relation. -/
def localObjects (span : Submodule.span k {x | x ∈ cols} = ⊤)
    (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y') : Fintype (Fiber.Object A s) :=
  Fintype.ofEquiv _ (points A s cols rows span sep)

end SHIGURE.Ariadne.StrictList
