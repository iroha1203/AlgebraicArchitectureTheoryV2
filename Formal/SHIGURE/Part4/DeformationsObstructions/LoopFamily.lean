import Formal.SHIGURE.Part4.DeformationsObstructions.LoopTriangle
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopVertex

/-! # Independent edge corrections in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} (g : Transitions D)
  {A B : Region U} {i j k l : I}

/-- Corrections are chosen independently only for the strictly
ascending pairs, on their full double intersections. -/
abbrev Family (D : Diagram.{u,v,t,r,z} U) :=
  ∀ s : Simplex I 1, Aut (D.obj (here (s 0) (overlap_le U s 0)))

/-- With fixed reference transitions, choices of corrections are in
bijection with all transition systems between the fixed objects. -/
def correct : Family D ≃ Transitions D where
  toFun a s := g s ≫ (a s).hom
  invFun b s := difference (g s) (b s)
  left_inv _ := funext fun _ => unique _ _
  right_inv _ := funext fun _ => recover _ _

/-- The convention on an ascending edge is postcomposition. -/
theorem correct_apply (a : Family D) (s : Simplex I 1) :
    correct g a s = g s ≫ (a s).hom := rfl

/-- On an arbitrary common domain, the change is read at the
target, using the extensions of both systems to all ordered pairs. -/
def atPair (a : Family D) (hi : A ≤ piece U i) (hj : A ≤ piece U j) :
    Aut (D.obj (here i hi)) :=
  difference (g.entry hi hj) ((correct g a).entry hi hj)

/-- The change is determined by the actual new arrow. -/
theorem compose (a : Family D) (hi : A ≤ piece U i) (hj : A ≤ piece U j) :
    g.entry hi hj ≫ (atPair g a hi hj).hom = (correct g a).entry hi hj :=
  recover _ _

end SHIGURE.Banded.Loop
