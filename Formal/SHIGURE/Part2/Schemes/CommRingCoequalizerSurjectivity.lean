import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Surjectivity of a commutative-ring coequalizer projection

The image subring is another cofork. Its universal comparison splits the
image inclusion, so every element belongs to the image of the projection.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open CategoryTheory CategoryTheory.Limits
universe u

/-- A genuine coequalizer projection of commutative rings is surjective.
This uses the coequalizer universal property rather than epimorphy alone. -/
theorem commRing_cofork_projection_surjective {A B Q : CommRingCat.{u}}
    {f g : A ⟶ B} (p : B ⟶ Q) (condition : f ≫ p = g ≫ p)
    (colimit : IsColimit (Cofork.ofπ p condition)) : Function.Surjective p := by
  let imageMap : B ⟶ CommRingCat.of p.hom.range := CommRingCat.ofHom p.hom.rangeRestrict
  let inclusion : CommRingCat.of p.hom.range ⟶ Q := CommRingCat.ofHom p.hom.range.subtype
  have imageCondition : f ≫ imageMap = g ≫ imageMap := by
    ext x
    exact congrArg (fun h : A ⟶ Q => h x) condition
  let comparison : Q ⟶ CommRingCat.of p.hom.range :=
    colimit.desc (Cofork.ofπ imageMap imageCondition)
  have factorization : p ≫ comparison = imageMap :=
    Cofork.IsColimit.π_desc colimit
  haveI : Epi p := epi_of_isColimit_cofork colimit
  have split : comparison ≫ inclusion = 𝟙 Q := by
    apply (cancel_epi p).1
    rw [← Category.assoc, factorization]
    rfl
  intro z
  obtain ⟨x, hx⟩ := (comparison z).property
  refine ⟨x, hx.trans ?_⟩
  exact congrArg (fun h : Q ⟶ Q => h z) split

end SHIGURE.SchemeDescent
