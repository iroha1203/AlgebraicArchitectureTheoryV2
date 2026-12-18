import Formal.SHIGURE.Part4.DeformationsObstructions.LoopSheaf
import Formal.SHIGURE.Part4.DeformationsObstructions.BandRestriction

/-! # Restriction of the automorphism sheaf in Proposition 12.18

## Implementation notes

The intersection poset supplies exactly the restrictions needed for
the loop identities. No claim that every set-theoretic cover of a
region is a descent cover is needed. The group sheaf constructor uses
the topology on which descent of arrows is available.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Opposite Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
variable (D : Diagram.{u,v,t,r,z} U) {A B : Region U}

/-- The regions of the intersection diagram inside a given domain. -/
abbrev Within (A : Region U) := {B : Region U // B ≤ A}

/-- Read one of the named local or global objects on each smaller
intersection, using the actual comparison arrows of the diagram. -/
def system (a : Tag D.G A) : Local (Within A) where
  Obj X := D.Obj X.unop.val
  cat _ := D.cat _
  pt X := D.obj (narrow X.unop.property a)
  cut f g := D.cut (show _ ≤ _ from f.unop.le) g
  cut_id _ := D.cut_id _ _
  cut_comp _ _ _ := D.cut_comp _ _ _
  self _ := D.cut_self _
  chain _ _ _ := (D.cut_cut _ _ _).symm

/-- Restriction on automorphisms can equally be read directly on the
original diagram, with no presentation of a section over a larger set. -/
def restrict (h : B ≤ A) {a : Tag D.G A} :
    Aut (D.obj a) →* Aut (D.obj (narrow h a)) where
  toFun b := asIso (D.cut h b.hom)
  map_one' := Aut.ext (D.cut_id _ _)
  map_mul' b c := Aut.ext (D.cut_comp _ c.hom b.hom)

variable {D}

/-- A section is restricted by applying the arrow restriction. -/
theorem restrict_hom (h : B ≤ A) {a : Tag D.G A} (b : Aut (D.obj a)) :
    (restrict D h b).hom = D.cut h b.hom := rfl

end SHIGURE.Banded.Loop
