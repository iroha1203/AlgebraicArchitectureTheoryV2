import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsData

/-! # Theorem 10.3 for sheaf models over a Zariski cover

The local test for each Law applies to arbitrary sheaf carriers. The chart
isomorphisms of the matching sheaf transfer that test to the given datum.
-/

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section
namespace SHIGURE.SheafLaws
open Copying SheafCover

variable {S : Scheme.{u}} (T : Theory.{u}) (C : Scheme.OpenCover.{u} S)

/-- A sheaf structure satisfies all written Laws exactly when its restrictions do. -/
theorem lawful_iff (A : Fiber T.signature S) :
    lawful T S A ↔ onCharts T C ((comparison C T.signature).obj A) :=
  ⟨fun h i l => restrictStructure_holdsLaw (C.f i) A (T.law l) (h l),
    fun h l => holdsLaw_of_openCover C A (T.law l) (fun i => h i l)⟩

/-- The matching sheaf satisfies precisely the Laws common to all the charts. -/
theorem glue_lawful_iff (D : Data C T.signature) :
    lawful T S (D.glue D.coherent) ↔ onCharts T C D := by
  constructor
  · intro h i l
    exact SheafStructure.holdsLaw_of_iso (D.restrictGlueIso D.coherent i) (T.law l)
      ((lawful_iff T C _).mp h i l)
  · exact fun h l => D.glue_holdsLaw D.coherent (T.law l) (fun i => h i l)

/-- Each component of an isomorphism of descent data transports every Law. -/
theorem onCharts_of_iso {D E : Data C T.signature} (e : D ≅ E) (h : onCharts T C D) :
    onCharts T C E :=
  fun i l => SheafStructure.holdsLaw_of_iso
    ((project (C := C) (sig := T.signature) i).mapIso e) (T.law l) (h i l)

/-- Restriction of sheaf models to the descent category of Definition 10.2. -/
def modelComparison : (lawful T S).FullSubcategory ⥤ (onCharts T C).FullSubcategory :=
  TensorLaws.restrict (comparison C T.signature) (lawful T S) (onCharts T C) (lawful_iff T C)

/-- Theorem 10.3 for all sheaf models and all primitive-preserving arrows. -/
instance modelIsEquivalence : (modelComparison T C).IsEquivalence :=
  TensorLaws.restrict_isEquivalence (comparison C T.signature) (lawful T S) (onCharts T C)
    (lawful_iff T C) (onCharts_of_iso T C)

/-- The chart component is the original restriction of the structure map. -/
theorem modelComparison_map {A B : (lawful T S).FullSubcategory} (f : A ⟶ B) (i : C.I₀) :
    ((modelComparison T C).map f).hom.app i =
      (restrictStructureFunctor T.signature (C.f i)).map f.hom := rfl

end SHIGURE.SheafLaws
