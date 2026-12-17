import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDifferential
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordReduce

/-! # Linear face relations after reduction and on infinitesimal translations -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)

universe r s
variable (K : Cells.{w,t,r,s} V)

/-- Surjectivity descends the linear face relation from the larger algebra. -/
theorem aligned_reduce (hp : Function.Surjective π) (h : (P.extend B).Aligned K) :
    (P.extend R).Aligned K := by
  intro f
  apply LinearEquiv.ext
  intro a
  obtain ⟨b,rfl⟩ := onto π (P.A (K.src f)) hp a
  rw [← reduce_carry,← reduce_carry,h f]

/-- The face relation over the larger algebra already implies the one needed
for the coefficient complex, without requiring a faithful algebra over the base. -/
theorem aligned_kernel [∀ x, Module.Free k (P.A x)] (h : (P.extend B).Aligned K) :
    (P.tensor (Kernel π)).Aligned K := by
  intro f
  apply LinearEquiv.ext
  intro a
  apply faithful π (P.A (K.tgt f))
  rw [insert_carry,insert_carry,h f]

end Core

end SHIGURE.AffineReduction
