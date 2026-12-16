import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionTests
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveExample

/-! # Testing the diagonal with the labels of Example 10.5 -/

noncomputable section
namespace SHIGURE.SheafCover.Example
open AlgebraicGeometry CategoryTheory Copying Nerve
variable (S : Scheme.{0})

/-- The reduct retaining no sort. -/
def noneLeft : Signature.{0} :=
  ⟨Empty, Empty, Empty, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

/-- Drop the sort that carries the two labels. -/
def drop : SignatureNames noneLeft names :=
  ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim,
    (fun i => nomatch i), (fun i => nomatch i), (fun i => nomatch i), (fun i => nomatch i)⟩

/-- The visible sort detects the swap. The empty reduct misses the same failure. -/
theorem reduct_contrast (x : S) :
    let L := reduct (cover S) (SignatureNames.identity names)
    valid (cover S) names (L.move (pack (datum S)).obj) ∧
    ¬ valid (cover S) names (L.move (flipped S)) ∧
    valid (cover S) noneLeft ((reduct (cover S) drop).move (flipped S)) := by
  refine ⟨reduct_valid _ _ _ (unit_contrast S x).1, fun h => ?_, fun s => nomatch s⟩
  exact (unit_contrast S x).2 ((reduct_iff _ _ _).mp h)

end SHIGURE.SheafCover.Example
