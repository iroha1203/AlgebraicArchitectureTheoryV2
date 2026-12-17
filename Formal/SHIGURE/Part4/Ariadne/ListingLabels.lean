import Formal.SHIGURE.Part4.Ariadne.ListingData

/-! # Listing the labels between two endpoints in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Listing
open Blocks Effective
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B)
variable (T : Y →ₗ[k] X) [Fintype B] [DecidableEq k]
  (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k))

/-- Step 5. Filter the finite vertex space by the original action
between the chosen primitive pairs. -/
def original (p q : X × Z) : Finset B :=
  Finset.univ.filter fun b => Effective.arrow A xs zs p q b = true

/-- Step 5. Filter the same labels by (11.10) on encoded endpoints.
There is no quotient by labels inducing the same displacement. -/
def labels (p q : Z × X) : Finset B :=
  Finset.univ.filter fun b => reident A T xs zs p q b = true

end SHIGURE.Ariadne.Listing
