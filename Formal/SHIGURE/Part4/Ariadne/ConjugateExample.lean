import Formal.SHIGURE.Part4.Ariadne.ConjugateKernel
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefectExample

/-! # Detecting nonzero defects after conjugation in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Conjugate
open CategoryTheory ReferenceExample
universe u
variable {G : Type u} [CommGroup G]

/-- Even a nonidentity change of the chosen object cannot remove a
nonzero discrepancy on the parallel edges of the single-object model. -/
theorem test (e : SingleObj.star G ≅ SingleObj.star G) (g : G) (f : CellExample.cells.F) :
    kernel (selection G) (selection G) (x := CellExample.cells.tgt f)
      (x' := CellExample.cells.tgt f) e ((frame g).delta f) = 0 ↔ g = 1 :=
  (zero _ _ _ _).trans (delta_iff g f)

end SHIGURE.Ariadne.Conjugate
