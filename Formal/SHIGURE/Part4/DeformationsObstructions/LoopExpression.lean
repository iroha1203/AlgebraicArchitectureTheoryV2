import Formal.SHIGURE.Part4.DeformationsObstructions.LoopEdges

/-! # The full correction formula of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} (g : Transitions D)
  {A B : Region U} {i j k l : I}
variable (a : Family D)

/-- The right hand side of the correction equation on a common region. -/
def expression (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k) :
    Aut (D.obj (here i hi)) :=
  atPair g a hi hj * transport (g.entry hi hj) (atPair g a hj hk) *
    around g hi hj hk * (atPair g a hi hk)⁻¹

/-- The right hand side computes the new loop, with no ordering or
distinctness assumption on the three indices. -/
theorem formula (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k) :
    around (correct g a) hi hj hk = expression g a hi hj hk := by
  rw [around,← compose g a hi hj,← compose g a hj hk,← compose g a hi hk]
  exact changed _ _ _ _ _ _

/-- Triviality of the expression detects commutativity of the exact
triangle of corrected transitions. -/
theorem equation (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k) :
    expression g a hi hj hk = 1 ↔
      (correct g a).entry hj hk ≫ (correct g a).entry hi hj = (correct g a).entry hi hk := by
  rw [← formula,around,defect_one]

end SHIGURE.Banded.Loop
