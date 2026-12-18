import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeMeet
import Formal.SHIGURE.Part4.DeformationsObstructions.BandAll

/-! # From ordered transitions to Definition 10.2 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))
  [LinearOrder c.Index] (g : Transitions (diagram c p))

/-- A Chapter 10 isomorphism on a full pair intersection. -/
def edge (i j : c.Index) :
    (res (inter_le_right (c.piece i) (c.piece j))).obj (p j) ≅
      (res (inter_le_left (c.piece i) (c.piece j))).obj (p i) :=
  (g.entry (left c i j) (right c i j)).iso

/-- The comparison transports in the pull recover the transition on
any common region, even for reversed or repeated indices. -/
theorem edge_pull {A : Region (patches c)} {i j : c.Index}
    (hi : A ≤ piece (patches c) i) (hj : A ≤ piece (patches c) j) :
    Inclusion.pull (modelPresheaf P) (h := inter_le_right (c.piece i) (c.piece j))
      (k := inter_le_left (c.piece i) (c.piece j)) (A := p j) (B := p i)
      (edge c p g i j).hom (smaller c (common c hi hj)) =
      (g.entry hi hj).iso.hom :=
  congrArg (fun f => f.iso.hom) (g.cut_entry (common c hi hj) (left c i j) (right c i j))

end Native

end SHIGURE.Banded.Loop
