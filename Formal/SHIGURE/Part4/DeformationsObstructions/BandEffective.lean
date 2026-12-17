import Formal.SHIGURE.Part4.DeformationsObstructions.BandIdentification
import Formal.SHIGURE.Part4.DeformationsObstructions.BandCoherent

/-! # Effective descent with a fixed family of local objects -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

/-- Realization by a single global object with given local identifications. -/
def Realized (g : Transitions D) : Prop :=
  ∃ (x : D.G) (t : Identification D x), t.induced = g

/-- Effectivity at the given objects, with no requirement that automorphisms
vanish. Transitions must be defined on the full double intersections. -/
def Effective (D : Diagram.{u,v,t,r,z} U) : Prop :=
  ∀ g : Transitions D, g.Coherent → Realized g

/-- Ratios of actual identifications compose correctly even without effectivity. -/
theorem Identification.coherent {x : D.G} (t : Identification D x) : t.induced.Coherent := by
  intro s
  rw [t.link_induced,t.link_induced,t.link_induced,Category.assoc,IsIso.hom_inv_id_assoc]

/-- Realization implies compatibility in every such groupoid. -/
theorem Realized.coherent {g : Transitions D} (h : Realized g) : g.Coherent := by
  obtain ⟨x,t,rfl⟩ := h
  exact t.coherent

end SHIGURE.Banded
