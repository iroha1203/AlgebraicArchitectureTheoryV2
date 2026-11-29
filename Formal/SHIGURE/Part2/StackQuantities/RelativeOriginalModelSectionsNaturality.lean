import Formal.SHIGURE.Part2.StackQuantities.RelativeOriginalModelSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualProjectionSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAmbientSectionsNaturality

/-! # Naturality of actual sections of the original models

Target models use the original quantity restriction on their values.
The actual quotient projection is epic, so its proved section readout
reduces the comparison to the original ambient section naturality.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualScalarEvaluation
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Actual quotient sections restrict by the original quantity maps;
the target model's Law proof does not enter the comparison. -/
theorem originalModelLawSectionsEquiv_restrict {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T)))
    {hD : ∀ j, (B.setCarrier (⟨T,b⟩ : CoGrothendieck F) j).IsLocallySplit}
    {hD' : ∀ j, (B.setCarrier (CoGrothendieck.domainCartesianLift b f) j).IsLocallySplit}
    (q : OriginalModel P valid (⟨T,b⟩ : CoGrothendieck F) hD)
    (q' : OriginalModel P valid (CoGrothendieck.domainCartesianLift b f) hD')
    (values : q'.val = restrictOriginalQuantities P valid (CoGrothendieck.cartesianLift b f) q.val) :
    originalModelLawSectionsEquiv P valid atlas hA (CoGrothendieck.domainCartesianLift b f) hD' q' =
      (originalLawAlgebra P valid atlas hA).restrictedSection f b
        (originalModelLawSectionsEquiv P valid atlas hA (⟨T,b⟩ : CoGrothendieck F) hD q) := by
  haveI := originalLawProjection_epi P valid atlas hA (CoGrothendieck.domainCartesianLift b f)
  apply (cancel_epi (originalLawProjection P valid atlas hA
    (CoGrothendieck.domainCartesianLift b f))).1
  calc
    _ = quantityAmbientSectionsEquiv P valid atlas hA (CoGrothendieck.domainCartesianLift b f) hD' q'.val :=
      originalModelLawSectionsEquiv_projection P valid atlas hA _ q'
    _ = quantityAmbientSectionsEquiv P valid atlas hA (CoGrothendieck.domainCartesianLift b f) hD'
        (restrictOriginalQuantities P valid (CoGrothendieck.cartesianLift b f) q.val) :=
      congrArg (quantityAmbientSectionsEquiv P valid atlas hA _ hD') values
    _ = (P.symmetricAlgebra valid atlas hA).restrictedSection f b
        (quantityAmbientSectionsEquiv P valid atlas hA (⟨T,b⟩ : CoGrothendieck F) hD q.val) :=
      quantityAmbientSectionsEquiv_restrict P valid atlas hA f b q.val
    _ = (P.symmetricAlgebra valid atlas hA).restrictedSection f b
        (originalLawProjection P valid atlas hA (⟨T,b⟩ : CoGrothendieck F) ≫
          originalModelLawSectionsEquiv P valid atlas hA (⟨T,b⟩ : CoGrothendieck F) hD q) :=
      congrArg ((P.symmetricAlgebra valid atlas hA).restrictedSection f b)
        (originalModelLawSectionsEquiv_projection P valid atlas hA _ q).symm
    _ = _ := (originalLawProjection_restrict P valid atlas hA f b _).symm

/-- Actual quotient sections respect the original inverse structure
restriction of quantities, independently of target Law-proof choices. -/
theorem originalModelLawSectionsEquiv_structure (T : Scheme.{u})
    {x y : F.obj (.mk (op T))} (h : x ⟶ y)
    {hD : ∀ j, (B.setCarrier (⟨T,x⟩ : CoGrothendieck F) j).IsLocallySplit}
    {hD' : ∀ j, (B.setCarrier (⟨T,y⟩ : CoGrothendieck F) j).IsLocallySplit}
    (q : OriginalModel P valid (⟨T,x⟩ : CoGrothendieck F) hD)
    (q' : OriginalModel P valid (⟨T,y⟩ : CoGrothendieck F) hD')
    (values : letI := hA.2.1 T
      q'.val = restrictOriginalQuantities P valid ((CoGrothendieck.ι F T).map (inv h)) q.val) :
    originalModelLawSectionsEquiv P valid atlas hA (⟨T,y⟩ : CoGrothendieck F) hD' q' =
      ((originalLawAlgebra P valid atlas hA).sectionsFunctor T).map h
        (originalModelLawSectionsEquiv P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) hD q) := by
  letI := hA.2.1 T
  haveI := originalLawProjection_epi P valid atlas hA (⟨T,y⟩ : CoGrothendieck F)
  apply (cancel_epi (originalLawProjection P valid atlas hA (⟨T,y⟩ : CoGrothendieck F))).1
  calc
    _ = quantityAmbientSectionsEquiv P valid atlas hA (⟨T,y⟩ : CoGrothendieck F) hD' q'.val :=
      originalModelLawSectionsEquiv_projection P valid atlas hA _ q'
    _ = quantityAmbientSectionsEquiv P valid atlas hA (⟨T,y⟩ : CoGrothendieck F) hD'
        (restrictOriginalQuantities P valid ((CoGrothendieck.ι F T).map (inv h)) q.val) :=
      congrArg (quantityAmbientSectionsEquiv P valid atlas hA _ hD') values
    _ = ((P.symmetricAlgebra valid atlas hA).sectionsFunctor T).map h
        (quantityAmbientSectionsEquiv P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) hD q.val) :=
      quantityAmbientSectionsEquiv_structure P valid atlas hA T h q.val
    _ = ((P.symmetricAlgebra valid atlas hA).sectionsFunctor T).map h
        (originalLawProjection P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) ≫
          originalModelLawSectionsEquiv P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) hD q) :=
      congrArg (((P.symmetricAlgebra valid atlas hA).sectionsFunctor T).map h)
        (originalModelLawSectionsEquiv_projection P valid atlas hA _ q).symm
    _ = _ := (originalLawProjection_structure P valid atlas hA T h _).symm

end SHIGURE.StackQuantities.ResidualOnStack
