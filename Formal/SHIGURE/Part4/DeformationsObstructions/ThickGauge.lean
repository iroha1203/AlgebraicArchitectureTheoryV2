import Formal.SHIGURE.Part4.DeformationsObstructions.ThickVertexIso
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDifferential

/-! # Families of actual vertex identifications in Section 12.4 -/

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


/-- All vertex automorphisms with identity core and identity reduction. -/
abbrev Gauge := ∀ x, Vertex π (P.A x)

/-- The square for an actual edge, on every input. -/
def Intertwines (f g : P.Family B) (b : P.Gauge π) : Prop :=
  ∀ (e : Edge V) a, (b e.2.1).val ((f e).val a) = (g e).val ((b e.1).val a)

variable [∀ x, Module.Free k (P.A x)]

/-- Extract or reconstruct all comparison maps independently at the vertices. -/
def gauges : P.Gauge π ≃ (P.tensor (Kernel π)).C0 :=
  Equiv.piCongrRight fun x => vertexIso π (P.A x)

/-- The extracted vector recovers the actual comparison on arbitrary inputs. -/
theorem gauge_apply (b : P.Gauge π) (i : V) (a : B ⊗[k] P.A i) :
    (b i).val a = insert π (P.A i) (P.gauges π b i) + a :=
  vertex_apply π (P.A i) (b i) a

/-- Reconstructed comparisons translate by the included coefficient. -/
theorem gauge_symm (b : (P.tensor (Kernel π)).C0) (i : V) (a : B ⊗[k] P.A i) :
    ((P.gauges π).symm b i).val a = insert π (P.A i) (b i) + a :=
  vertex_symm_apply π (P.A i) (b i) a

/-- A vertex identification is literally the identity just when its
translation vanishes. -/
theorem stationary (b : P.Gauge π) (i : V) :
    (∀ a, (b i).val a = a) ↔ P.gauges π b i = 0 := by
  constructor
  · intro h
    apply faithful π (P.A i)
    have e := h 0
    rw [P.gauge_apply] at e
    simpa only [map_zero,add_zero] using e
  · intro h a
    rw [P.gauge_apply,h,map_zero,zero_add]

end Core

end SHIGURE.AffineReduction
