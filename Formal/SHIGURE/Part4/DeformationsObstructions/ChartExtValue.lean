import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtMap
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickObstruction
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction

/-! # The specified cotangent class maps to the actual cellular defect -/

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
variable (hp : Function.Surjective f) (sq : RingHom.ker f ^ 2 = ⊥)
  (e : (P.extend T).Aligned K)


/-- The comparison at the original point takes the class of Theorem 12.2
to the class of the original positive discrepancy of Section 12.4. -/
theorem ext_value (r : src.Respects L) (h : P.Coherent K T src.family a) :
    extMap f src hp idn v sq e
        (FamilyLift.obstruction f (c.represent D v) (original f src idn) hp) =
      src.obstruction L Set.univ r e h := by
  let y := point f src idn v
  letI := y.toAlgebra
  letI : IsScalarTower S c.Ring D := IsScalarTower.of_algebraMap_eq' y.comp_algebraMap.symm
  let F := presentationLift f src idn v hp rfl
  change descend f src idn v hp sq rfl e
    (Cotangent.extOne (CommAlgCat.of S c.Ring)
      (Cotangent.coefficients (CommAlgCat.of S c.Ring) y f hp)
      (quotientGenerators c.relations)
      (Cotangent.specifiedExt (CommAlgCat.of S c.Ring) y f hp)) = _
  have hv : c.conormal f hp v sq (Extension.Cotangent.map F) = src.cycle L r e h :=
    Subtype.ext (Subtype.ext (primitive f src idn v hp sq rfl))
  have he := Relation.read_specified (CommAlgCat.of S c.Ring) y f hp
    (quotientGenerators c.relations) F
  refine (congrArg (descend f src idn v hp sq rfl e) he).trans ?_
  rw [descend_apply,hv]
  rfl

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
