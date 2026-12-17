import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRestriction
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartTensorValue
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartIdealCycle

/-! # The conormal evaluation map to relative cocycles of Section 12.4 -/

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

variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
  [Finite (Edge V)] (v : c.Valid)
open Algebra SquareZero
variable [Algebra c.Ring D] [IsScalarTower S c.Ring D]
  (hp : Function.Surjective f) (sq : RingHom.ker f ^ 2 = ⊥)


/-- Evaluation of all relation-preserving functionals into the relative
cycle module, before dividing out derivations. -/
def conormal (v : c.Valid) (sq : RingHom.ker f ^ 2 = ⊥) :
    ((quotientGenerators c.relations).toExtension.Cotangent →ₗ[c.Ring]
       (Extension.ofSurjective f hp).Cotangent) →+
      ((P.tensor (Kernel (f.restrictScalars k))).r2 K L).toAddMonoidHom.ker :=
  (c.toCycles v).comp (Relation.restrict c.relations k f hp sq)

/-- Evaluating an ambient lift on each relation reads the corresponding
entry of the actual discrepancy of the family of affine maps. -/
theorem conormal_value
    (F : (quotientGenerators c.relations).toExtension.Hom (Extension.ofSurjective f hp))
    (i : K.F) :
    insert (f.restrictScalars k) (P.A (K.tgt i))
      ((c.conormal f hp v sq (Extension.Cotangent.map F)).val.val i) =
    P.residual K T (c.over T).face (c.ambientEquiv T F.toAlgHom).val i := by
  let g : Ambient P K L S →ₐ[S] T := F.toAlgHom
  let m := Relation.restrict c.relations k f hp sq (Extension.Cotangent.map F)
  rw [← c.eval_defect]
  refine (insert_value _ _ m c.includeIdeal (g.restrictScalars k).toLinearMap
    (Relation.restrict_map c.relations k f hp sq F) (c.idealFaces v i)).trans ?_
  exact congrArg ((g.restrictScalars k).toLinearMap.rTensor (P.A (K.tgt i)))
    (congrFun (c.recover_faces v) i)

end Constants
end Core

end SHIGURE.AffineReduction
