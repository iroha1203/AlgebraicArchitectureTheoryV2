import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleMain
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseExamples

/-! # Transitivity with nonflat coefficients in C.1 -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory Pretriangulated

/-- The reduction of the integers modulo two is not flat, but the
resulting triangle is distinguished in the standard derived category. -/
theorem transitivity_mod_two :
    let A := CommAlgCat.of ℤ (ZMod 2)
    let f : CommAlgCat.of ℤ ℤ →ₐ[ℤ] A := Algebra.ofId ℤ (ZMod 2)
    letI := HasDerivedCategory.standard (ModuleCat.{0} A)
    (¬ Module.Flat ℤ (ZMod 2)) ∧
      transitivityTriangle f ∈ distTriang (DerivedCategory (ModuleCat.{0} A)) := by
  intro A f
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  exact ⟨lowerComparison_mod_two.1, transitivity_distinguished f⟩

end SHIGURE.Transitivity
