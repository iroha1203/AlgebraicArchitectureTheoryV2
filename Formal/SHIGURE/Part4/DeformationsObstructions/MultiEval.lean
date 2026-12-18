import Formal.SHIGURE.Part4.DeformationsObstructions.MultiArithmetic
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiVariables

/-! # Adjusted substitutions in Theorem 12.16

## Implementation notes

The two substitution identities retain every coefficient. Keeping the
pair corrections in the triple identity makes their independence explicit
and avoids recovering products from powers by division.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)

/-- Coordinates with directions u, v and pair correction x. -/
def pairAt (u v x : ι → k) (i : ι) : Pair k := pack₂ (a i) (u i) (v i) (x i)

/-- The pair corrections x, y, z correspond to 12, 13, 23, respectively. -/
def tripleAt (u v w x y z t : ι → k) (i : ι) : Triple k :=
  pack₃ (a i) (u i) (v i) (w i) (x i) (y i) (z i) (t i)

omit [CommRing k] in
/-- Read the four components at a single coordinate. -/
theorem pairAt_apply (u v x : ι → k) (i : ι) :
    pairAt a u v x i = pack₂ (a i) (u i) (v i) (x i) := rfl

omit [CommRing k] in
/-- Read the eight components at a single coordinate. -/
theorem tripleAt_apply (u v w x y z t : ι → k) (i : ι) :
    tripleAt a u v w x y z t i =
      pack₃ (a i) (u i) (v i) (w i) (x i) (y i) (z i) (t i) := rfl

/-- Unbundled first, second and third coefficients, before imposing symmetry. -/
structure Terms (ι : Type v) (k : Type u) where
  /-- Directional coefficient. -/
  d : (ι → k) → k
  /-- Mixed coefficient of two parameters. -/
  b : (ι → k) → (ι → k) → k
  /-- Mixed coefficient of three parameters. -/
  c : (ι → k) → (ι → k) → (ι → k) → k

namespace Terms
variable (F : Terms ι k)

/-- The second-order term after the correction x. -/
def pair (u v x : ι → k) : k := F.d x + F.b u v

/-- The residual of Theorem 12.16 before the last correction. -/
def residual (u v w x y z : ι → k) : k :=
  F.c u v w + F.b u z + F.b v y + F.b w x

/-- Separate the first-order correction from the mixed coefficient. -/
theorem pair_eq (u v x : ι → k) : F.pair u v x = F.d x + F.b u v := rfl

/-- Each pair correction is coupled with the remaining direction. -/
theorem residual_eq (u v w x y z : ι → k) :
    F.residual u v w x y z = F.c u v w + F.b u z + F.b v y + F.b w x := rfl

/-- Both substitutions, including all corrections, evaluate as claimed. -/
structure Expands : Prop where
  /-- All four pair coefficients. -/
  two : ∀ u v x, aeval (pairAt a u v x) p =
    pack₂ (aeval a p) (F.d u) (F.d v) (F.pair u v x)
  /-- All eight triple coefficients. -/
  three : ∀ u v w x y z t, aeval (tripleAt a u v w x y z t) p =
    pack₃ (aeval a p) (F.d u) (F.d v) (F.d w) (F.pair u v x) (F.pair u w y)
      (F.pair v w z) (F.residual u v w x y z + F.d t)

end Terms

end SHIGURE.Mixed
