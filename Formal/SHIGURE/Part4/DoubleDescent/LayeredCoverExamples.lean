import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTests
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsCombined
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmeticExample

/-! # Tests on fixed tensor and polynomial overlap data of Theorem 10.3 -/

noncomputable section
namespace SHIGURE.DomainLaws.Example
open AlgebraicGeometry CategoryTheory SchemeDescent TensorDomains.Example CoeffPairs.Nerve
universe v

/-- Keeping the tensor equation fixed, only the inclusion from the zero domain
to the whole relation passes on the family of transitions on every cover. -/
theorem nerve_contrast (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ))) :
    let D := (DomainCover.comparison sig U).obj model
    let L := DomainCover.localValid sig U
    let M := localLaws equations (fun _ : Unit => ⟨[], partialDomain, relation⟩) (𝟙 _) U
    let N := localLaws equations (fun _ : Unit => ⟨[], relation, partialDomain⟩) (𝟙 _) U
    (both L M D.obj ∧ ¬ both L N D.obj) ∧
      checked (both L M) (pack D.obj).obj ∧ ¬ checked (both L N) (pack D.obj).obj := by
  intro D L M N
  have p := (both_iff L M D).mpr (local_contrast U).1
  have n : ¬ both L N D.obj := fun h => (local_contrast U).2 ((both_iff L N D).mp h)
  exact ⟨⟨p, n⟩, (checked_iff _ _).mpr p, fun h => n ((checked_iff _ _).mp h)⟩

end SHIGURE.DomainLaws.Example

namespace SHIGURE.PolyCover.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations CoeffPairs.Nerve
open SheafPolynomialQuadraticExamples ActualModelExamples SheafPolynomialTwoThreeDescentExamples
open ArithmeticSheafExample

/-- The same rank-one pair distinguishes the scalar 2 from 1 after encoding. -/
theorem nerve_contrast :
    let L := localLaws actualEquations (fun _ => 1) quadraticBounds localCover (Int.castRingHom _)
    checked (L (stateEquation 2)) (pack framedPair).obj ∧
      ¬ checked (L (stateEquation 1)) (pack framedPair).obj :=
  ⟨(checked_iff _ _).mpr local_contrast.1, fun h => local_contrast.2 ((checked_iff _ _).mp h)⟩

end SHIGURE.PolyCover.Example
