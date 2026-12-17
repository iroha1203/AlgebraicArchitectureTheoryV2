import Formal.SHIGURE.Part4.DeformationsObstructions.ChartOriginal

/-! # Ambient lifts above the original chart point

## Implementation notes

Section 12.4 compares residuals before the equations vanish. The
ambient polynomial point remembers only the given edge lifts and fixed
coefficients. Requiring a point of the quotient here would already solve
the lifting problem and exclude obstructed examples.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
namespace Constants
variable {P K L} {S : Type u} [CommRing S] [Algebra k S]
  (c : P.Constants K L S)
  (T : Type u) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]

variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)
namespace Comparison
variable {c} {a : (P.extend T).C2 K}
  (src : P.Source (f.restrictScalars k) K a)
  (idn : c.over T = src.constants L)
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
  [Finite (Edge V)] (v : c.Valid)


/-- Recover the whole edge family from its ambient polynomial map in Section 12.4. -/
theorem ambientEquiv_atFamily (c : P.Constants K L S) (T : Type u) [CommRing T]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] (g : c.Extensions T) :
    c.ambientEquiv T (c.atFamily T g) = g :=
  (c.ambientEquiv T).apply_symm_apply g

/-- The point used for the application of Theorem 12.2. -/
def point : c.Ring →ₐ[S] D := (c.represent D v).symm (original f src idn)

/-- The relation between an ambient lift and an edgewise lift
uses the original operations, before the face equations are imposed. -/
theorem over_point (g : Ambient P K L S →ₐ[S] T) :
    f.comp g = (point f src idn v).comp c.project ↔
      ∀ e, Reduces (f.restrictScalars k) (P.ρ e) ((c.ambientEquiv T g).val e) (src.original e) := by
  have a : c.ambientEquiv D ((point f src idn v).comp c.project) =
      (original f src idn).val :=
    congrArg Subtype.val ((c.represent D v).apply_symm_apply (original f src idn))
  rw [← (c.ambientEquiv D).injective.eq_iff,a]
  constructor
  · intro h e
    apply (reduces_iff _ _ _ _).mpr
    have p := c.ambient_map f g
    rw [h] at p
    exact congrFun p e
  · intro h
    apply Subtype.ext
    funext e
    apply (translation (P.ρ e) D).injective
    exact (congrFun (c.ambient_map f g) e).symm.trans ((reduces_iff _ _ _ _).mp (h e))

/-- The reference family supplies an ambient lift even for an obstructed point. -/
theorem reference_over :
    f.comp (c.atFamily T (reference f src idn)) = (point f src idn v).comp c.project := by
  rw [over_point,ambientEquiv_atFamily]
  exact fun e => (src.lift e).property

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
