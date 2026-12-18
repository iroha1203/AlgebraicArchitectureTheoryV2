import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalRelative
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConormal
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonNatural

/-! # Using the low-degree comparison in every degree -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory Transitivity KaehlerDifferential

/-- The universal example supplies the additional vanishing needed
to remove the truncation from the first comparison of C.1. -/
theorem full_quasi : QuasiIso (Cotangent.comparison (CommAlgCat.of S A)) := by
  let U := CommAlgCat.of S A
  constructor
  intro i
  by_cases h : -1 ≤ i
  · exact Cotangent.comparison_at U i h
  · haveI := Cotangent.standard_support U
    have hz : (Cotangent.cochain U).ExactAt i :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (relative_zero i (by omega))
    exact (quasiIsoAt_iff_exactAt _ _ hz).mpr ((Cotangent.standard U).exactAt_of_isGE (-1) i
      (by omega))

/-- The two-term conormal complex of the displayed presentation
represents the entire relative cotangent complex. -/
def relativeIso [HasDerivedCategory.{w} (ModuleCat.{0} A)] :
    DerivedCategory.Q.obj (Cotangent.cochain (CommAlgCat.of S A)) ≅
      DerivedCategory.Q.obj (Conormal.cochain G.toExtension) := by
  haveI := full_quasi
  exact asIso (DerivedCategory.Q.map (Cotangent.comparison (CommAlgCat.of S A))) ≪≫
    Conormal.derivedChange (Cotangent.generators (CommAlgCat.of S A) 0) G

end SHIGURE.Universal
