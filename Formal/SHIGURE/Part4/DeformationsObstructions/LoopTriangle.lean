import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFour
import Formal.SHIGURE.Part4.DeformationsObstructions.BandAll

/-! # The actual local loops of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} (g : Transitions D)
  {A B : Region U} {i j k l : I}

/-- Read the loop on any common domain, with arbitrary index order. -/
def around (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k) :
    Aut (D.obj (here i hi)) :=
  defect (g.entry hi hj) (g.entry hj hk) (g.entry hi hk)

/-- The loop on a smaller common domain agrees with restriction. -/
theorem cut_around (h : B ≤ A) (hi : A ≤ piece U i)
    (hj : A ≤ piece U j) (hk : A ≤ piece U k) :
    restrict D h (around g hi hj hk) =
      around g (h.trans hi) (h.trans hj) (h.trans hk) := by
  rw [around,around,restrict_defect,g.cut_entry,g.cut_entry,g.cut_entry]

/-- The first identity on the triple intersection, including any
smaller region on which a section may be given. -/
theorem two_paths (hi : A ≤ piece U i) (hj : A ≤ piece U j)
    (hk : A ≤ piece U k) (a : Aut (D.obj (here k hk))) :
    transport (g.entry hi hj) (transport (g.entry hj hk) a) =
      around g hi hj hk * transport (g.entry hi hk) a * (around g hi hj hk)⁻¹ :=
  conjugation _ _ _ _

/-- The fourfold identity on every such intersection. -/
theorem four_paths (hi : A ≤ piece U i) (hj : A ≤ piece U j)
    (hk : A ≤ piece U k) (hl : A ≤ piece U l) :
    around g hi hj hk * around g hi hk hl =
      transport (g.entry hi hj) (around g hj hk hl) * around g hi hj hl :=
  four _ _ _ _ _ _

end SHIGURE.Banded.Loop
