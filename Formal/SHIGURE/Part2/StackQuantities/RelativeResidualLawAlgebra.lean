import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOnStack
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAlgebra

/-! # The actual quotient by the original Cartesian residual source

All source data are generated from the original primitive sheaves, written
Laws, and common atlas. The quotient's QC, Cartesian, and algebra coherence
are supplied by its actual coequalizer construction.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
universe u

/-- The natural module inclusion square gives the source square used by the quotient through
the algebra pullback adjunction. -/
private theorem natural_as_algebra_mate {F : StackGeometry.SchemePF.{u}}
    (C : QuasiCoherentAlgebraOnStack F) (M : ModuleOnStackData F)
    (i : ∀ T, M.module T ⟶ algebraUnderlyingModule (C.algebra T).algebraSheaf)
    {S T : CoGrothendieck F} (f : S ⟶ T)
    (h : (Scheme.Modules.pullback f.base).map (i T) ≫ (algebraModuleOnStack C).transition f = M.transition f ≫ i S) :
    ResidualAlgebra.pullbackSourceMap (M.module T) (C.algebra T).algebraSheaf (i T) f.base ≫
        (algebraUnderlyingFunctor S.base).map (ResidualAlgebra.algebraMate C f) =
      M.transition f ≫ i S := by
  change ((Scheme.Modules.pullback f.base).map (i T) ≫
      pullbackAlgebraUnderlyingMap f.base (C.algebra T).algebraSheaf) ≫
        (algebraUnderlyingFunctor S.base).map
          (((pullbackAlgebraAdjunction f.base).homEquiv _ _).symm (C.transition f)) = _
  rewrite [Category.assoc, ← algebraModuleOnStack_transition C f]
  exact h

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original generated source and inclusion supply every genuine input
to the arbitrary-test residual quotient construction. -/
def originalResidualSourceData : ResidualAlgebra.CartesianSourceData (P.symmetricAlgebra valid atlas hA) where
  source := originalResidualModule P valid atlas hA
  quasiCoherent := (originalResidualModule_properties P valid atlas hA).1
  cartesian := (originalResidualModule_properties P valid atlas hA).2.1
  inclusion := originalResidualInclusion P valid atlas hA
  natural f := natural_as_algebra_mate (P.symmetricAlgebra valid atlas hA)
    (originalResidualModule P valid atlas hA) (originalResidualInclusion P valid atlas hA) f
    (originalResidualInclusion_natural P valid atlas hA f)

/-- The actual QC Cartesian Law algebra is constructed as the coequalizer
that annihilates the full original residual source on every test. -/
def originalLawAlgebra : QuasiCoherentAlgebraOnStack F :=
  (originalResidualSourceData P valid atlas hA).quotientAlgebra

/-- The actual original ambient algebra maps to its constructed Law quotient. -/
def originalLawProjection (T : CoGrothendieck F) :
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf ⟶
      ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf :=
  (originalResidualSourceData P valid atlas hA).projection T

/-- The constructed original quotient projection is natural on all stack-test arrows. -/
theorem originalLawProjection_natural {S T : CoGrothendieck F} (f : S ⟶ T) :
    originalLawProjection P valid atlas hA T ≫ (originalLawAlgebra P valid atlas hA).transition f =
      (P.symmetricAlgebra valid atlas hA).transition f ≫
        (pushforwardAlgebra f.base).map (originalLawProjection P valid atlas hA S) :=
  (originalResidualSourceData P valid atlas hA).projection_natural f

/-- Sections of the actual quotient correspond to original ambient sections
that annihilate the constructed full residual source. -/
def originalLawSectionsEquiv {T : Scheme.{u}} (b : F.obj (.mk (op T))) :
    (originalLawAlgebra P valid atlas hA).sections b ≃
      {s : (P.symmetricAlgebra valid atlas hA).sections b //
        originalResidualInclusion P valid atlas hA ⟨T,b⟩ ≫ (algebraUnderlyingFunctor T).map s = 0} :=
  (originalResidualSourceData P valid atlas hA).sectionsEquiv b

/-- The section comparison uses the actual original quotient projection. -/
theorem originalLawSectionsEquiv_apply {T : Scheme.{u}} (b : F.obj (.mk (op T)))
    (s : (originalLawAlgebra P valid atlas hA).sections b) :
    (originalLawSectionsEquiv P valid atlas hA b s).val = originalLawProjection P valid atlas hA ⟨T,b⟩ ≫ s :=
  (originalResidualSourceData P valid atlas hA).sectionsEquiv_apply b s

end SHIGURE.StackQuantities.ResidualOnStack
