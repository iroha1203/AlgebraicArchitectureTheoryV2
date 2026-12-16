import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsTensor
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsCombined

/-! # Keeping the domain test on the same tensor family in Theorem 10.6 -/

noncomputable section
namespace SHIGURE.DomainLaws.Example
open AlgebraicGeometry CategoryTheory SchemeDescent TensorDomains TensorDomains.Example
universe v
variable (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ)))

/-- The written vanishing equation with the inclusion from zero into the full relation. -/
def original : (laws equations (fun _ : Unit => ⟨[], partialDomain, relation⟩) (𝟙 _)).FullSubcategory :=
  ⟨model, family_contrast.1⟩

/-- Both contexts use the same family of transitions over the given flat cover. -/
def onTwoCharts :=
  ((coefficientFamily (fun _ : Bool => equations)
    (fun _ => fun _ : Unit => ⟨[], partialDomain, relation⟩) (𝟙 _) U).obj (fun _ => original)).obj

/-- Reversing the inclusion at just one index changes admission of this family. -/
theorem tests_contrast :
    coefficientTests (fun _ : Bool => equations)
      (fun _ => fun _ : Unit => ⟨[], partialDomain, relation⟩) (𝟙 _) U (onTwoCharts U) ∧
    ¬ coefficientTests (fun _ : Bool => equations)
      (fun i => fun _ : Unit => if i then ⟨[], relation, partialDomain⟩
        else ⟨[], partialDomain, relation⟩) (𝟙 _) U (onTwoCharts U) := by
  refine ⟨coefficientFamily_tests _ _ _ _ (fun _ => original), fun h => ?_⟩
  obtain ⟨_, _, h'⟩ := h true
  exact (local_contrast U).2 h'

end SHIGURE.DomainLaws.Example
