import Formal.SHIGURE.Part4.DeformationsObstructions.BandTransition

/-! # Identifications with the restrictions of a single global lift -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

/-- A choice of actual isomorphisms from the restriction of the same
global object to every fixed local object. -/
def Identification (D : Diagram.{u,v,t,r,z} U) (x : D.G) :=
  ∀ i : I, D.obj (everywhere (piece U i) x) ⟶ D.obj (here i (le_refl (piece U i)))

variable {x : D.G}
namespace Identification
variable (t : Identification D x) {A : Region U} {i j : I}

/-- Read a local identification on a common intersection. -/
def read (hi : A ≤ piece U i) :
    D.obj (everywhere A x) ⟶ D.obj (here i hi) := D.cut hi (t i)

/-- The ratio of the two identifications goes from the later local object
to the earlier one via the global lift on the common region. -/
def induced : Transitions D := fun s =>
  inv (t.read (overlap_le U s 1)) ≫ t.read (overlap_le U s 0)

/-- Compute the induced transition before further restriction. -/
theorem induced_apply (s : Simplex I 1) :
    t.induced s = inv (t.read (overlap_le U s 1)) ≫ t.read (overlap_le U s 0) := rfl

omit [LinearOrder I] in
/-- Restriction evaluates the same local identification. -/
theorem cut_read {B : Region U} (h : B ≤ A) (hi : A ≤ piece U i) :
    D.cut h (t.read hi) = t.read (h.trans hi) := D.cut_cut _ _ _

/-- Both sides pass through the restriction of the same global object. -/
theorem link_induced (hi : A ≤ piece U i) (hj : A ≤ piece U j) (e : i < j) :
    t.induced.link hi hj e = inv (t.read hj) ≫ t.read hi := by
  change D.cut (pair_le hi hj e) (t.induced (pair e)) = _
  rw [t.induced_apply,D.cut_comp,D.cut_inv,t.cut_read,t.cut_read]

end Identification

end SHIGURE.Banded
