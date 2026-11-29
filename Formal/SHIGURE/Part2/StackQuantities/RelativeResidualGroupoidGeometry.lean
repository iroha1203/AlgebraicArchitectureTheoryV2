import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore
import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoid

/-! # The original represented atlas relation

The representation and its flat projections are selected from the actual
original atlas property, before constructing any residual groupoid action.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGroupoidGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
open StackGeometry
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual self relation is represented by the original atlas property. -/
def representation : AtlasGroupoid.Representation F atlas.point :=
  Classical.choose (hA.2.2.1 atlas.chart atlas.point)

/-- The chosen original relation projection is flat, locally finitely
presented, and surjective by the original atlas property. -/
theorem representation_properties :
    Flat (representation P atlas hA).projection ∧
      LocallyOfFinitePresentation (representation P atlas hA).projection ∧
        Surjective (representation P atlas hA).projection :=
  Classical.choose_spec (hA.2.2.1 atlas.chart atlas.point)

/-- The original target projection is flat. -/
instance target_flat : Flat (AtlasGroupoid.target (representation P atlas hA)) := by
  letI : Flat (representation P atlas hA).projection := (representation_properties P atlas hA).1
  exact AtlasGroupoid.target_flat (representation P atlas hA)

/-- Inversion transports flatness of the original target projection to the source. -/
instance source_flat : Flat (AtlasGroupoid.source (representation P atlas hA)) := by
  letI : Flat (representation P atlas hA).projection := (representation_properties P atlas hA).1
  exact AtlasGroupoid.source_flat (representation P atlas hA)

end SHIGURE.StackQuantities.ResidualGroupoidGeometry
