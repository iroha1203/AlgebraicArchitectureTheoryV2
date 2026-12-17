import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPrimitive
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareCorrection

/-! # The change by a derivation is a relative coboundary -/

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
open Algebra SquareZero
variable [Algebra c.Ring D] [IsScalarTower S c.Ring D]
  (hp : Function.Surjective f) (sq : RingHom.ker f ^ 2 = ⊥)
  (p : IsScalarTower.toAlgHom S c.Ring D = point f src idn v)


include idn p in
/-- The derivative of every ambient correction evaluates to a relative
coboundary, with the positive sign in Section 12.4. -/
theorem coboundary (t : (quotientGenerators c.relations).toExtension.CotangentSpace →ₗ[c.Ring]
    (Extension.ofSurjective f hp).Cotangent) :
    ∃ u : (P.tensor (Kernel (f.restrictScalars k))).allowed K L Set.univ,
      (c.conormal f hp v sq (Conormal.dual _ _ t)).val =
        (P.tensor (Kernel (f.restrictScalars k))).r1 K L Set.univ u := by
  let G := quotientGenerators c.relations
  let E := Extension.ofSurjective f hp
  let F := presentationLift f src idn v hp p
  let H := correct (E := E) sq G F (fun i => t (G.cotangentSpaceBasis i))
  have d : Conormal.dual _ _ t = Extension.Cotangent.map H - Extension.Cotangent.map F := by
    rw [Extension.Cotangent.map_sub_map]
    have r : H.sub F = t := correct_sub (E := E) sq G F t
    rw [r]
    rfl
  exact ⟨displacement f src idn v H.toAlgHom (lift_over f src idn v hp p H),by
    rw [d,map_sub]
    apply Subtype.ext
    change (c.conormal f hp v sq (Extension.Cotangent.map H)).val.val -
        (c.conormal f hp v sq (Extension.Cotangent.map F)).val.val = _
    rw [translated f src idn v hp sq p H,primitive f src idn v hp sq p,add_sub_cancel_left]
    rfl⟩

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
