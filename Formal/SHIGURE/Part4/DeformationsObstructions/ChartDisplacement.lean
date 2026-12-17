import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPresent
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConstraints

/-! # Extract the relative displacement of an ambient lift -/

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


variable (g : Ambient P K L S →ₐ[S] T)
  (q : f.comp g = (point f src idn v).comp c.project)

/-- Edge lifts from the ambient polynomial map, with no additional
assumption on the values of any moving face. -/
def edgesOver (q : f.comp g = (point f src idn v).comp c.project) : src.Edges :=
  fun e => ⟨(c.ambientEquiv T g).val e,(over_point f src idn v g).mp q e⟩

/-- The displacement relative to the prescribed lifts belongs to the
space of corrections vanishing on all fixed edges. -/
def displacement (q : f.comp g = (point f src idn v).comp c.project) :
    (P.tensor (Kernel (f.restrictScalars k))).allowed K L Set.univ := by
  refine ⟨src.lifts.symm (edgesOver f src idn v g q),?_⟩
  rw [← src.keeps_iff,Equiv.apply_symm_apply]
  rintro e (he | ⟨i,hi,rfl⟩)
  · apply (translation (P.ρ e) T).injective
    have eqn := (c.ambientEquiv T g).property ⟨e,he⟩
    rw [congrArg (fun d => d.edge ⟨e,he⟩) idn] at eqn
    exact eqn
  · exact (hi trivial).elim

/-- Restoring the displacement restores the entire family. -/
theorem displaced : src.changeBy (displacement f src idn v g q).val =
    (c.ambientEquiv T g).val := src.recover (edgesOver f src idn v g q)

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
