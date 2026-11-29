import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLawAlgebra

/-! # The original residual source and its Cartesian quotient

The full source, its natural inclusion and flat-test monicity, and the actual
quotient algebra are constructed from the original primitive data and atlas.
-/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)
  (valid : P.Valid) (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid)

/-- The residual module descends as a module even on nonflat tests.
Its map to the symmetric algebra is constructed separately. -/
def StackQuantityProblem.residualModule (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid) : ModuleOnStackData F :=
  ResidualOnStack.originalResidualModule P valid atlas atlas_valid

/-- Theorem 6.10: the residual source is a quasi-coherent Cartesian
module on all tests; injectivity of its inclusion is a separate assertion. -/
theorem StackQuantityProblem.residualModule_properties :
    (P.residualModule valid atlas atlas_valid).IsQuasiCoherent ∧
      (P.residualModule valid atlas atlas_valid).IsCartesian ∧
        (P.residualModule valid atlas atlas_valid).IsCoherent :=
  ResidualOnStack.originalResidualModule_properties P valid atlas atlas_valid

/-- The descended residual morphism on any test, without an injectivity field. -/
def StackQuantityProblem.residualInclusion (T : CoGrothendieck F) :
    (P.residualModule valid atlas atlas_valid).module T ⟶
      algebraUnderlyingModule ((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf :=
  ResidualOnStack.originalResidualInclusion P valid atlas atlas_valid T

/-- Naturality of the original descended inclusion as a module morphism.
Its pullback is not required to be mono for this square to commute. -/
theorem StackQuantityProblem.residualInclusion_natural {T T' : CoGrothendieck F} (f : T' ⟶ T) :
    (Scheme.Modules.pullback f.base).map (P.residualInclusion valid atlas atlas_valid T) ≫
      (algebraModuleOnStack (P.symmetricAlgebra valid atlas atlas_valid)).transition f =
        (P.residualModule valid atlas atlas_valid).transition f ≫
          P.residualInclusion valid atlas atlas_valid T' :=
  ResidualOnStack.originalResidualInclusion_natural P valid atlas atlas_valid f

/-- Injectivity is required exactly on flat tests, as in Theorem 6.10. -/
theorem StackQuantityProblem.residualInclusion_mono_on_flat
    (T : CoGrothendieck F) (flat : PrimitiveStructureOnStack.IsFlatTest T)
    :
    Mono (P.residualInclusion valid atlas atlas_valid T) :=
  ResidualOnStack.originalResidualInclusion_mono_on_flat P valid atlas atlas_valid T flat

/-- The image submodule on an arbitrary test scheme; this operation remains
meaningful when the pulled-back residual morphism fails to be injective. -/
def StackQuantityProblem.imageIdealModule (T : CoGrothendieck F) : T.base.Modules :=
  Limits.image (P.residualInclusion valid atlas atlas_valid T)

/-- Theorem 6.10 constructs the quotient as an actual Cartesian quasi-coherent
algebra, to which Appendix B.7 applies directly. -/
def StackQuantityProblem.lawAlgebra (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid) : QuasiCoherentAlgebraOnStack F :=
  ResidualOnStack.originalLawAlgebra P valid atlas atlas_valid

end SHIGURE.StackQuantities
