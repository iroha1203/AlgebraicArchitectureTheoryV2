import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGroupoidAction
import Formal.SHIGURE.Part2.StackQuantities.RelativeFlatTests
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleCoherence
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleAmbientMaps
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleFlatMonomorphisms

/-! # The original Cartesian residual source and its natural inclusion

The original chart ideals and constructed relation action generate the source
on all tests. Flatness is used only for monicity of the separately constructed map.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualPieceSources ResidualGroupoidSources
universe u
/-- Quasi-coherent pullback fibers read monicity of the original atlas map on flat scheme
tests. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- A source isomorphism preserves monicity of the atlas map after applying the given
comparison functor. -/
private theorem mono_map_from_sourceIso {C D : Type*} [Category* C] [Category* D]
    (H : C ⥤ D) {A M N : C} (e : A ≅ M) (m : A ⟶ N) (n : M ⟶ N)
    (h : m = e.hom ≫ n) [Mono (H.map n)] : Mono (H.map m) := by
  rw [h, H.map_comp]
  infer_instance

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual original residual atlas action generates its full source on every test. -/
def originalResidualModule : ModuleOnStackData F :=
  (residualAtlasAction P valid atlas hA).moduleOnStackData hA.2.2.1 hA.2.1

/-- Quasi-coherence, full Cartesian pullback, and identity/composition of the
original generated source follow from actual atlas descent. -/
theorem originalResidualModule_properties :
    (originalResidualModule P valid atlas hA).IsQuasiCoherent ∧
      (originalResidualModule P valid atlas hA).IsCartesian ∧
        (originalResidualModule P valid atlas hA).IsCoherent :=
  ⟨(residualAtlasAction P valid atlas hA).moduleOnStackData_quasiCoherent hA.2.2.1 hA.2.1,
    (residualAtlasAction P valid atlas hA).moduleOnStackData_cartesian hA.2.2.1 hA.2.1,
    (residualAtlasAction P valid atlas hA).moduleOnStackData_isCoherent hA.2.2.1 hA.2.1⟩

/-- The actual original equivariant inclusion descends to every test, while
the source remains the full descended module rather than its image. -/
def originalResidualInclusion (T : CoGrothendieck F) :
    (originalResidualModule P valid atlas hA).module T ⟶
      algebraUnderlyingModule ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf :=
  (residualAtlasAction P valid atlas hA).ambientTestMap hA.2.2.1
    (residualAmbientFamily P valid atlas hA) (residualAmbientFamily_properties P valid atlas hA).1
    (residualAmbientFamily_properties P valid atlas hA).2.1
    (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 (residualAtlasMap P valid atlas hA) T

/-- The constructed original inclusion is natural for every stack-test arrow,
including nonflat arrows where the map may fail to be monic. -/
theorem originalResidualInclusion_natural {T T' : CoGrothendieck F} (f : T' ⟶ T) :
    (Scheme.Modules.pullback f.base).map (originalResidualInclusion P valid atlas hA T) ≫
        (algebraModuleOnStack (P.symmetricAlgebra valid atlas hA)).transition f =
      (originalResidualModule P valid atlas hA).transition f ≫ originalResidualInclusion P valid atlas hA T' :=
  (residualAtlasAction P valid atlas hA).ambientTestMap_naturality hA.2.2.1
    (residualAmbientFamily P valid atlas hA) (residualAmbientFamily_properties P valid atlas hA).1
    (residualAmbientFamily_properties P valid atlas hA).2.1
    (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 (residualAtlasMap P valid atlas hA) f

/-- The actual generated atlas map retains monicity after every flat scheme pullback. -/
theorem residualAtlasMap_flat_mono {Y : Scheme.{u}} (g : Y ⟶ atlas.chart) (flat : Flat g) :
    Mono ((Q.map g.op.toLoc).toFunctor.map (residualAtlasMap P valid atlas hA).hom) := by
  haveI : Mono ((Q.map g.op.toLoc).toFunctor.map (commonAtlasResidualMap P valid atlas hA)) :=
    commonAtlasResidualMap_flat_mono P valid atlas hA g flat
  exact mono_map_from_sourceIso (Q.map g.op.toLoc).toFunctor (residualAtlasSourceIso P valid atlas hA)
    (residualAtlasMap P valid atlas hA).hom (commonAtlasResidualMap P valid atlas hA)
    (residualAtlasMap_hom P valid atlas hA)

/-- On the original flat fppf site the actual source inclusion is natively monic.
No monicity assertion is imposed on arbitrary nonflat tests. -/
theorem originalResidualInclusion_mono_on_flat (T : CoGrothendieck F)
    (flat : PrimitiveStructureOnStack.IsFlatTest T) : Mono (originalResidualInclusion P valid atlas hA T) :=
  (residualAtlasAction P valid atlas hA).ambientTestMap_mono hA.2.2.1
    (residualAmbientFamily P valid atlas hA) (residualAmbientFamily_properties P valid atlas hA).1
    (residualAmbientFamily_properties P valid atlas hA).2.1
    (residualAmbientFamily_properties P valid atlas hA).2.2 hA.2.1 (residualAtlasMap P valid atlas hA)
    (fun {_Z} g h => residualAtlasMap_flat_mono P valid atlas hA g h) flat

end SHIGURE.StackQuantities.ResidualOnStack
