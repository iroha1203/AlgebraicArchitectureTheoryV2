import Formal.SHIGURE.Part4.Ariadne.EliminateData
import Formal.SHIGURE.Part4.Ariadne.BlocksData

/-! # Computing (11.9) and (11.10) from a single elimination

## Implementation notes

Work on ordinary pairs. No proof of membership in a quotient or subtype
is needed to evaluate these formulas. Use the same transformation T for
all inputs, including the finite validity checks in the next module.
The linear maps may be evaluated on finite arrays in the supplied bases.
-/

namespace SHIGURE.Ariadne.Effective
open Blocks
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (T : Y →ₗ[k] X)

/-- Step 5 of Theorem 11.7. Compute the linear transformation once
from a list of source columns and target coordinate forms. -/
def prepare [DecidableEq k] (cols : List X) (rows : List (Y →ₗ[k] k)) : Y →ₗ[k] X :=
  Eliminate.solve A.D cols rows

/-- Public value and remaining private freedom of a primitive pair,
using the elimination of the internal block in (11.9). -/
def encode (p : X × Z) : Z × X :=
  (p.2, p.1 - T (A.r - A.F p.2))

/-- Reconstruct both supports in (11.9) by adding the internal coordinate
to the computed lift for this public value. -/
def decode (p : Z × X) : X × Z :=
  (T (A.r - A.F p.1) + p.2, p.1)

/-- Compute the target of the arrow labelled b in (11.10).
The same T removes the part of the displacement outside the kernel. -/
def target (p : Z × X) (b : B) : Z × X :=
  (p.1 + A.c b, p.2 + (A.a b - T (A.D (A.a b))))

/-- Original displacement before internal elimination in Theorem 11.7.
Both parts are supplied by the vertex differential of the system. -/
def translate (p : X × Z) (b : B) : X × Z :=
  p + (A.a b, A.c b)

end SHIGURE.Ariadne.Effective
