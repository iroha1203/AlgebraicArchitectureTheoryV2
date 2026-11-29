import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOriginalLaws
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLawAlgebra

/-! # Actual quotient sections of the original quantity/Law models

The independent original Law semantics restricts the quantity universal
property to the actual annihilating ambient sections. The constructed
quotient universal property then supplies the actual Law algebra section.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualScalarEvaluation
universe u

/-- The reconstructed quotient projection is epic because its native
coequalizer projection is epic and reconstruction is invertible. -/
private theorem source_projection_epi {F : StackGeometry.SchemePF.{u}}
    (C : QuasiCoherentAlgebraOnStack F) (D : ResidualAlgebra.CartesianSourceData C)
    (T : CoGrothendieck F) : Epi (D.projection T) := by
  change Epi (D.π T ≫ (D.sheafIso T).inv)
  infer_instance

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Actual original model data give exactly annihilating ambient sections,
using the independently proved original Law equivalence. -/
def originalModelAmbientSectionsEquiv (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) :
    OriginalModel P valid T hD ≃
      {s : (P.symmetricAlgebra valid atlas hA).sections T.fiber //
        originalResidualInclusion P valid atlas hA T ≫ (algebraUnderlyingFunctor T.base).map s = 0} :=
  (quantityAmbientSectionsEquiv P valid atlas hA T hD).subtypeEquiv
    (originalLawsHold_iff_originalResidualInclusion_eq_zero P valid atlas hA T)

/-- The original typed quantities and independent Laws are exactly
sections of the actual constructed Law quotient algebra. -/
def originalModelLawSectionsEquiv (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) :
    OriginalModel P valid T hD ≃ (originalLawAlgebra P valid atlas hA).sections T.fiber :=
  (originalModelAmbientSectionsEquiv P valid atlas hA T hD).trans
    (originalLawSectionsEquiv P valid atlas hA T.fiber).symm

/-- The actual original quotient projection is an epimorphism. -/
theorem originalLawProjection_epi (T : CoGrothendieck F) :
    Epi (originalLawProjection P valid atlas hA T) :=
  source_projection_epi (P.symmetricAlgebra valid atlas hA) (originalResidualSourceData P valid atlas hA) T

/-- Projecting an actual model section recovers its original quantity
scalar extension through the actual ambient reconstruction. -/
theorem originalModelLawSectionsEquiv_projection (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit} (q : OriginalModel P valid T hD) :
    originalLawProjection P valid atlas hA T ≫ originalModelLawSectionsEquiv P valid atlas hA T hD q =
      quantityAmbientSectionsEquiv P valid atlas hA T hD q.val := by
  have h := congrArg Subtype.val ((originalLawSectionsEquiv P valid atlas hA T.fiber).apply_symm_apply
    (originalModelAmbientSectionsEquiv P valid atlas hA T hD q))
  rewrite [originalLawSectionsEquiv_apply] at h
  exact h

end SHIGURE.StackQuantities.ResidualOnStack
