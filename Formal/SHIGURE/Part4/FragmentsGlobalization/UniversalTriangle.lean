import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConcentration
import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleMain
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! # High vanishing for the third term of a distinguished triangle -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory
universe w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

open Pretriangulated

/-- Cohomology of an actual complex at its derived image. -/
theorem vanishing (X : CochainComplex C ℤ) (i : ℤ) :
    IsZero ((homologyFunctor C i).obj (DerivedCategory.Q.obj X)) ↔ IsZero (X.homology i) := by
  let e := (homologyFunctorFactors C i).app X
  exact ⟨fun h => h.of_iso e.symm,fun h => h.of_iso e⟩

/-- Concentration of the first two terms forces vanishing below degree minus one. -/
theorem third (T : Triangle (DerivedCategory C)) (h : T ∈ distTriang _)
    (i : ℤ) (hm : IsZero ((homologyFunctor C i).obj T.obj₂))
    (hl : IsZero ((homologyFunctor C (i+1)).obj T.obj₁)) :
    IsZero ((homologyFunctor C i).obj T.obj₃) := by
  have e := HomologySequence.exact₃ T h i (i+1) rfl
  have mono := e.mono_g (hm.eq_of_src _ _)
  exact IsZero.of_mono (HomologySequence.δ T i (i+1) rfl) hl

end SHIGURE.Universal
