import Formal.SHIGURE.Part4.Ariadne.EffectiveCorrespondence
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Image

/-! # Enumerating two presentations of the same objects in Theorem 11.7

## Implementation notes

The finite field and the bases supply separate listings of the two
supports. The original equation is evaluated independently of the
elimination. The second filter tests the public relation and internal
kernel. The ambient pair types are exchanged, even if neither filter
accepts any pair.
-/

namespace SHIGURE.Ariadne.Listing
open Blocks Effective
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B)
variable (T : Y →ₗ[k] X)

/-- Step 5. Use the two arithmetic operations of (11.9) as a
permutation between the ambient arrays of pairs. -/
def swap : X × Z ≃ Z × X where
  toFun := encode A T
  invFun := decode A T
  left_inv := decode_encode A T
  right_inv := encode_decode A T

variable [Fintype X] [Fintype Z] [DecidableEq k] (rows : List (Y →ₗ[k] k))

/-- Step 5. Run the original equation on every private/public pair. -/
def direct : Finset (X × Z) :=
  Finset.univ.filter fun p => primitive A rows p = true

/-- Step 5. List all surviving public values paired with every vector
in the internal kernel, using the same rows as the original test. -/
def reduced : Finset (Z × X) :=
  Finset.univ.filter fun p => valid A T rows p = true

end SHIGURE.Ariadne.Listing
