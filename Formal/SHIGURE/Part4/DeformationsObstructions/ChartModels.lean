import Formal.SHIGURE.Part4.DeformationsObstructions.ChartVanish

/-! # Representability of the actual fixed-frame families -/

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
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable [Finite (Edge V)]

/-- The model determined by a point is obtained by evaluating the
universal operations at that very point. -/
def model (v : c.Valid) (f : c.Ring →ₐ[S] T) : c.Models T :=
  ⟨c.ambientEquiv T (f.comp c.project),(c.relations_iff T v _).mp (c.project_le T f)⟩

/-- The coordinates of an honest family kill the entire ideal. -/
theorem atFamily_le (v : c.Valid) (g : c.Models T) :
    c.relations ≤ RingHom.ker (c.atFamily T g.val) := by
  rw [relations_iff _ _ v,atFamily,Equiv.apply_symm_apply]
  exact g.property

/-- The point of the chart specified by the actual family of operations. -/
def realizeModel (v : c.Valid) (g : c.Models T) : c.Ring →ₐ[S] T :=
  Ideal.Quotient.liftₐ c.relations (c.atFamily T g.val) (fun _ hz => c.atFamily_le T v g hz)

/-- Evaluation on the underlying ambient ring recovers every translation. -/
theorem realizeModel_comp (v : c.Valid) (g : c.Models T) :
    (c.realizeModel T v g).comp c.project = c.atFamily T g.val :=
  Ideal.Quotient.liftₐ_comp _ _ _

end Constants
end Core

end SHIGURE.AffineReduction
