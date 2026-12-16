import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsData

/-! # Zariski coefficient descent for copying models after Theorem 10.3

The chart isomorphisms of the matching sheaf identify all primitive data.
Composing with the native splittings on each chart gives a splitting of
the glued structure on the composite open cover, as in Chapter 4.
-/

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section
namespace SHIGURE.SheafLaws
open Copying SheafCover

variable {S : Scheme.{u}} (T : Theory.{u}) (C : Scheme.OpenCover.{u} S)

/-- An isomorphism transports the native splittings on the same open cover
and preserves the interpretation of each Law. -/
theorem copying_of_iso {A B : Fiber T.signature S} (e : A ≅ B)
    (h : zariskiCopyingProperty T S A) : zariskiCopyingProperty T S B := by
  refine ⟨?_, fun l => SheafStructure.holdsLaw_of_iso e (T.law l) (h.2 l)⟩
  obtain ⟨K, split⟩ := h.1
  refine ⟨K, fun i => ?_⟩
  obtain ⟨M, ⟨t⟩⟩ := split i
  exact ⟨M, ⟨(restrictStructureFunctor T.signature (K.f i)).mapIso e.symm ≪≫ t⟩⟩

/-- The component isomorphisms of a descent isomorphism transport the copying models. -/
theorem copied_of_iso {D E : Data C T.signature} (e : D ≅ E)
    (h : copied T C D) : copied T C E :=
  fun i => copying_of_iso T ((project (C := C) (sig := T.signature) i).mapIso e) (h i)

/-- The matching sheaf is a copying model precisely when every given chart is one. -/
theorem glue_copying_iff (D : Data C T.signature) :
    zariskiCopyingProperty T S (D.glue D.coherent) ↔ copied T C D := by
  constructor
  · intro h i
    exact copying_of_iso T (D.restrictGlueIso D.coherent i)
      ((restrictCopyingCoefficients T (C.f i)).obj ⟨D.glue D.coherent, h⟩).property
  · intro h
    exact (StructureCharts.glueModel D.coherent h).property

/-- The copying condition is local. Full faithfulness identifies the original
structure with the matching sheaf of its restrictions. -/
theorem copying_iff (A : Fiber T.signature S) :
    zariskiCopyingProperty T S A ↔ copied T C ((comparison C T.signature).obj A) := by
  constructor
  · intro h i
    exact ((restrictCopyingCoefficients T (C.f i)).obj ⟨A, h⟩).property
  · intro h
    let D := (comparison C T.signature).obj A
    let e : D.glue D.coherent ≅ A := (comparison C T.signature).preimageIso (effective D)
    exact copying_of_iso T e ((glue_copying_iff T C D).mpr h)

/-- Restrict locally split models and all their primitive-preserving morphisms. -/
def copyingComparison :
    (zariskiCopyingProperty T S).FullSubcategory ⥤ (copied T C).FullSubcategory :=
  TensorLaws.restrict (comparison C T.signature) _ _ (copying_iff T C)

/-- Zariski coefficient descent is effective on the copying category of Chapter 4. -/
instance copyingIsEquivalence : (copyingComparison T C).IsEquivalence :=
  TensorLaws.restrict_isEquivalence (comparison C T.signature) _ _
    (copying_iff T C) (copied_of_iso T C)

/-- Evaluate a copying datum in the copying model category of one chart. -/
def copyingProject (i : C.I₀) :
    (copied T C).FullSubcategory ⥤ (zariskiCopyingProperty T (C.X i)).FullSubcategory :=
  (zariskiCopyingProperty T (C.X i)).lift
    ((copied T C).ι ⋙ project (C := C) (sig := T.signature) i) (fun D => D.property i)

/-- Each component is the original coefficient restriction functor on objects and maps. -/
theorem copyingComparison_project (i : C.I₀) :
    copyingComparison T C ⋙ copyingProject T C i = restrictCopyingCoefficients T (C.f i) := rfl

/-- The descent square uses the original restricted primitive map on each chart. -/
theorem copyingComparison_map {A B : (zariskiCopyingProperty T S).FullSubcategory}
    (m : A ⟶ B) (i : C.I₀) :
    ((copyingComparison T C).map m).hom.app i =
      ((restrictCopyingCoefficients T (C.f i)).map m).hom := rfl

end SHIGURE.SheafLaws
