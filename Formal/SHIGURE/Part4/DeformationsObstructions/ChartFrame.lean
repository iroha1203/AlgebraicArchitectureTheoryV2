import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftTorsor

/-!
# Derivations on framed affine lifts in Section 12.4

## Implementation notes

The specified point of `FixedRing` makes both rings in the square-zero
extension algebras over the fixed coefficients. Derivations over the
original ground ring alone could change those coefficients. We transport
the action of Theorem 12.2 along `fixedPoints` so that each lift retains
its vertex identifications. Passing to components would forget them.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open Ariadne Quiver
universe u v w t r s
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
open Constants
namespace Source
variable {P : Core.{u,v,w,t} k V} {B R : Type u} [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] {π : B →ₐ[k] R} {K : Cells.{w,t,r,s} V}
  (L : Layout K) {a : (P.extend B).C2 K} (src : P.Source π K a)
  [Finite (Edge V)] [Finite K.F] [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
  (v : (src.constants L).Valid) (hp : Function.Surjective π)
  (h : RingHom.ker π ^ 2 = ⊥) (hne : Nonempty (src.Actual L Set.univ))

/-- Section 12.4, final comparison. For valid fixed data and a square-zero
extension, relative derivations act simply transitively on the full set
of actual lifts whenever it is nonempty. -/
def fixedTorsor :
    let x := (src.constants L).point v
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    let f := Chart.based π x
    let c := universal P K L
    let y := Comparison.original f src (src.fixed_value L v)
    letI := ((c.represent R (universal_valid P K L)).symm y).toAlgebra
    AddTorsor (_root_.Derivation (FixedRing P K L) c.Ring
      (Algebra.Extension.ofSurjective f hp).Cotangent) (src.Actual L Set.univ) := by
  let x := (src.constants L).point v
  letI := x.toRingHom.toAlgebra
  letI := (π.comp x).toRingHom.toAlgebra
  let f := Chart.based π x
  exact FamilyLift.action f ((universal P K L).represent R (universal_valid P K L))
    (Comparison.original f src (src.fixed_value L v)) (src.fixedPoints L v) hp h hne

/-- Coordinate formula for `fixedTorsor` in Section 12.4. Theorem 12.2
adds the unique representative in the square-zero kernel to the value
of every function on the relative chart. -/
theorem fixedTorsor_vadd_apply :
    let x := (src.constants L).point v
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    let f := Chart.based π x
    let c := universal P K L
    let y := Comparison.original f src (src.fixed_value L v)
    letI := ((c.represent R (universal_valid P K L)).symm y).toAlgebra
    let E := Algebra.Extension.ofSurjective f hp
    let e := src.fixedPoints L v
    ∀ (d : _root_.Derivation (FixedRing P K L) c.Ring E.Cotangent)
        (g : src.Actual L Set.univ) (z : c.Ring),
      (e.symm ((src.fixedTorsor L v hp h hne).vadd d g)).val z =
        (e.symm g).val z + (show B from SquareZero.includeCoeff (E := E) h (d z)) := by
  let x := (src.constants L).point v
  letI := x.toRingHom.toAlgebra
  letI := (π.comp x).toRingHom.toAlgebra
  let f := Chart.based π x
  exact FamilyLift.action_apply f ((universal P K L).represent R (universal_valid P K L))
    (Comparison.original f src (src.fixed_value L v)) (src.fixedPoints L v) hp h hne

end Source
end Core

end SHIGURE.AffineReduction
