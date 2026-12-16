import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsCopying
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsModels

/-! # Matching sheaves and the original copying comparison of Chapter 4 -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafLaws
open Copying SheafCover

variable {S : Scheme.{u}} (T : Theory.{u}) (C : Scheme.OpenCover.{u} S)

/-- Apply the local Law criterion to the actual matching structure. -/
def recover (D : (onCharts T C).FullSubcategory) : (lawful T S).FullSubcategory :=
  ⟨D.obj.glue D.obj.coherent, (glue_lawful_iff T C D.obj).mpr D.property⟩

/-- The recovered lawful model has the specified gluing isomorphisms. -/
def recoverIso (D : (onCharts T C).FullSubcategory) :
    (modelComparison T C).obj (recover T C D) ≅ D :=
  ObjectProperty.isoMk _ (effective D.obj)

/-- The same construction, with the native splittings supplied by Chapter 4. -/
def recoverCopy (D : (copied T C).FullSubcategory) :
    (zariskiCopyingProperty T S).FullSubcategory :=
  StructureCharts.glueModel D.obj.coherent D.property

/-- The original copying construction recovers the whole descent datum. -/
def recoverCopyIso (D : (copied T C).FullSubcategory) :
    (copyingComparison T C).obj (recoverCopy T C D) ≅ D :=
  ObjectProperty.isoMk _ (effective D.obj)

/-- The chart maps of the effective comparison are exactly those of Chapter 4. -/
theorem recoverCopyIso_app (D : (copied T C).FullSubcategory) (i : C.I₀) :
    (copyingProject T C i).map (recoverCopyIso T C D).hom =
      (StructureCharts.glueModelRestrictIso D.obj.coherent D.property i).hom := rfl

variable {T C}

/-- Recover every compatible family in the original copying model category. -/
def recoverMap {D E : (copied T C).FullSubcategory} (m : D ⟶ E) :
    recoverCopy T C D ⟶ recoverCopy T C E :=
  ObjectProperty.homMk (globalMap m.hom)

/-- Compatibility with the original coefficient functor and the same chart identifications. -/
theorem recoverMap_app {D E : (copied T C).FullSubcategory} (m : D ⟶ E) (i : C.I₀) :
    (restrictCopyingCoefficients T (C.f i)).map (recoverMap m) ≫
        (StructureCharts.glueModelRestrictIso E.obj.coherent E.property i).hom =
      (StructureCharts.glueModelRestrictIso D.obj.coherent D.property i).hom ≫
        (copyingProject T C i).map m :=
  ObjectProperty.hom_ext _ (globalMap_app m.hom i)

end SHIGURE.SheafLaws
