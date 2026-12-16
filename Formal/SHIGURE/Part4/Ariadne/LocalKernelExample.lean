import Formal.SHIGURE.Part4.Ariadne.LocalKernelData
import Formal.SHIGURE.Part4.Ariadne.SectionsExample

/-! # A relative repair on the closed face in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The relative edge differential cancels the restricted global defect. -/
theorem face_cancellation (g : G) :
    LocalKernel.d1 firstLoop boundary (selection G) (onFace g) =
      -LocalKernel.cut2 firstLoop boundary (selection G)
        (firstLoop.defect (frame g) (fixed_loop g)) :=
  Subtype.ext (onFace_equation g)

/-- Removing the correction leaves the same nontrivial discrepancy. -/
theorem face_uncorrected (g : G) (hg : g ≠ 1) :
    LocalKernel.d1 firstLoop boundary (selection G) 0 ≠
      -LocalKernel.cut2 firstLoop boundary (selection G)
        (firstLoop.defect (frame g) (fixed_loop g)) :=
  fun e => local_unchanged g hg (congrArg Subtype.val e)

end SHIGURE.Ariadne.ReferenceExample
