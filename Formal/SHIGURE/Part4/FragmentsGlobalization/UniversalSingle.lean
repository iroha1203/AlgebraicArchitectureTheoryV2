import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalProjective
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraComparison

/-! # Scalar extension of a complex concentrated in degree zero -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory
universe w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

open HomologicalComplex

omit [HasDerivedCategory C] in
/-- A single projective module is a K-projective complex. -/
theorem one_projective (M : C) [Projective M] :
    CochainComplex.IsKProjective ((single C (ComplexShape.up ℤ) 0).obj M) := by
  let K : CochainComplex C ℤ := (single C (ComplexShape.up ℤ) 0).obj M
  haveI : ∀ n, Projective (K.X n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact Projective.of_iso (singleObjXSelf _ 0 M).symm inferInstance
    · exact (isZero_single_obj_X _ 0 M n hn).projective
  exact CochainComplex.isKProjective_of_projective K 0

/-- Scalar extension preserves this identification in the homotopy category. -/
def mapSingle {D : Type t} [Category.{r} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {X : CochainComplex C ℤ} [X.IsKProjective] (M : C) [Projective M]
    (e : DerivedCategory.Q.obj X ≅ DerivedCategory.Q.obj ((single C (ComplexShape.up ℤ) 0).obj M)) :
    HomotopyEquiv ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((single C (ComplexShape.up ℤ) 0).obj M)) := by
  haveI := one_projective M
  exact F.mapHomotopyEquiv (HomotopyCategory.homotopyEquivOfIso (projectiveIso e))

end SHIGURE.Universal
