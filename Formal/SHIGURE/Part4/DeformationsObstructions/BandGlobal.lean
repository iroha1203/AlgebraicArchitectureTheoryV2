import Formal.SHIGURE.Part4.DeformationsObstructions.BandEffective
import Formal.SHIGURE.Part4.DeformationsObstructions.BandKill

/-! # Proposition 12.7 for a fixed family of objects

## Implementation notes

For Proposition 12.7 we need effectivity only for the chosen local
objects. Keeping their identifications with the restrictions of the
global object, rather than merely requiring a global object to exist,
makes it possible to read off the correction in the reverse direction.
Neither effectivity nor these identifications enter the construction
of the class on the original ordered cover.
-/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)

/-- The actual correction read from the local isomorphisms of a global lift. -/
def correction {x : D.G} (t : Identification D x) : Cochains M 1 :=
  fun s => L.ratio (t.induced s) (g s)

/-- This correction recovers precisely the ratios of the given identifications. -/
theorem correct {x : D.G} (t : Identification D x) :
    g.adjust L (g.correction L t) = t.induced :=
  (g.adjust_iff L _ _).mpr fun _ => rfl

/-- Vanishing is equivalent to obtaining the prescribed objects by descent
after correcting the original transitions. -/
theorem global_iff (hg : Aligned L g) (eff : Effective D) :
    g.obstruction L hg = 0 ↔ ∃ a : Cochains M 1, Realized (g.adjust L a) := by
  rw [g.rectify L hg]
  exact ⟨fun ⟨a,h⟩ => ⟨a,eff _ h⟩,fun ⟨a,h⟩ => ⟨a,h.coherent⟩⟩

/-- Equivalently one can ask for an actual global lift with local identifications.
The inverse implication uses their ratios and needs no effectivity. -/
theorem identified_iff (hg : Aligned L g) (eff : Effective D) :
    g.obstruction L hg = 0 ↔ ∃ x : D.G, Nonempty (Identification D x) := by
  constructor
  · intro h
    obtain ⟨_,x,t,_⟩ := (g.global_iff L hg eff).mp h
    exact ⟨x,⟨t⟩⟩
  · rintro ⟨x,⟨t⟩⟩
    refine (g.rectify L hg).mpr ⟨g.correction L t,?_⟩
    rw [g.correct L t]
    exact t.coherent

end Transitions

end SHIGURE.Banded
