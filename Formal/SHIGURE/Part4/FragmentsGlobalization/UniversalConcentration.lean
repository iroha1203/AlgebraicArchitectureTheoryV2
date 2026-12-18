import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalSingle

/-! # Vanishing away from the distinguished degree -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory
universe w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

open HomologicalComplex

/-- With K-projective representatives, scalar extension of the model
of a projective module has no cohomology outside degree zero. -/
theorem concentrated {D : Type t} [Category.{r} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {X : CochainComplex C ℤ} [X.IsKProjective] (M : C) [Projective M]
    (e : DerivedCategory.Q.obj X ≅ DerivedCategory.Q.obj ((single C (ComplexShape.up ℤ) 0).obj M))
    (i : ℤ) (hi : i ≠ 0) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X).homology i) := by
  apply IsZero.of_iso _ ((mapSingle F M e).toHomologyIso i)
  apply ExactAt.isZero_homology
  exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (isZero_single_obj_X _ 0 M i hi))

end SHIGURE.Universal
