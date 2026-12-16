import Formal.SHIGURE.Part4.Ariadne.SpaceExample
import Formal.SHIGURE.Part4.Ariadne.SpaceEquation
import Formal.SHIGURE.Part4.Ariadne.LocalRepairExample
import Formal.SHIGURE.Part4.Ariadne.LocalArrowExample

/-! # Recovering labels from the linear data of Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {k : Type u} [Field k]

/-- Read back the given local repair on the free loop from the linear fiber. -/
theorem fiber_label (a : k) :
    scalarLabel k vertex
      ((Space.solutions k (scalar_linear k) firstLoop boundary
        (frame (Multiplicative.ofAdd a)) (fixed_loop _)
        (facePlan (Multiplicative.ofAdd a))).val.val ⟨⟨vertex, vertex, true⟩, trivial⟩) = a :=
  relativeRight_label a

/-- When the vertex is free, the linear comparison retains every vertex label
even if the edge differential is zero. -/
theorem action_label (a : k) :
    scalarLabel k vertex ((Space.comparisons k (scalar_linear k) _ _
      (localShift (Multiplicative k) (Multiplicative.ofAdd a))).val.val ⟨vertex, trivial⟩) = a :=
  rfl

end SHIGURE.Ariadne.ReferenceExample
