import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualSourceImageBaseChange
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualSourceKernelSections

/-! # Arbitrary base change of the original residual image ideal

The original full residual source has the actual Cartesian comparison.
Its genuine natural inclusion and proved affine kernel/range equality
supply every input to the source-image base-change theorem.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualProjectionIdeals
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualOnStack ResidualAmbientCoordinates ResidualSourceKernelSections
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Every actual test arrow carries the original residual image ideal
to the new image ideal, retaining the whole Cartesian source and allowing nonflat maps. -/
theorem originalLawImageIdeal_baseChange {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    (originalLawImageIdeal P valid atlas hA T U.1).map
        (coordinateRingHom (P.symmetricAlgebra valid atlas hA) f U V inside) =
      originalLawImageIdeal P valid atlas hA T' V.1 := by
  let M : ModuleOnStackData F := originalResidualModule P valid atlas hA
  haveI : IsIso (M.transition f) := (originalResidualModule_properties P valid atlas hA).2.1 f
  apply sourceImage_baseChange (P.symmetricAlgebra valid atlas hA) hA.2.1 f
    (M.module T) (M.module T') ((originalResidualModule_properties P valid atlas hA).1 T)
    (asIso (M.transition f)) (originalResidualInclusion P valid atlas hA T)
    (originalResidualInclusion P valid atlas hA T')
    (originalResidualInclusion_natural P valid atlas hA f) U V inside
    (originalLawImageIdeal P valid atlas hA T U.1) (originalLawImageIdeal P valid atlas hA T' V.1)
  · apply Submodule.ext
    intro x
    exact (mem_originalLawImageIdeal_iff_source P valid atlas hA T U x).symm
  · apply Submodule.ext
    intro x
    exact (mem_originalLawImageIdeal_iff_source P valid atlas hA T' V x).symm

end SHIGURE.StackQuantities.ResidualProjectionIdeals
