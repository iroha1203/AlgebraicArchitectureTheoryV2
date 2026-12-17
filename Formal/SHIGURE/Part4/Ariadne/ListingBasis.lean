import Formal.SHIGURE.Part4.Ariadne.RepresentData
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.OfMap

/-! # Enumerating a finite-dimensional space over a finite field

## Implementation notes

The vector space need not have a supplied enumeration or decidable
equality. List all coefficient arrays and transport the enumeration
through the actual finite arithmetic of Theorem 11.7.
-/

namespace SHIGURE.Ariadne.Listing
open Represent Module
universe o u v
variable {k : Type o} [Field k] {X : Type u} [AddCommMonoid X] [Module k X]
  {I : Type v} [Fintype I]
  (cols : I → X) (rows : I → X →ₗ[k] k)

/-- Step 5. Compute each vector once, using all functions from the
given finite index set to the finite field. The inverse laws certify
that no coefficient choice is lost or repeated. -/
def vectors [Fintype k] [DecidableEq I]
    (inv : Function.LeftInverse (analyze rows) (synth cols) ∧
      Function.RightInverse (analyze rows) (synth cols)) : Fintype X :=
  Fintype.ofEquiv (I → k) ⟨synth cols, analyze rows, inv.1, inv.2⟩

/-- Step 5. A finite basis supplies the columns, rows and both laws
for the enumeration used on each support and on the vertex space. -/
noncomputable def ofBasis [Fintype k] [DecidableEq I] (b : Basis I k X) : Fintype X :=
  vectors b b.coord (Represent.inverse b)

end SHIGURE.Ariadne.Listing
