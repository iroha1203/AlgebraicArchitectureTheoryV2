import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramNaturality
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheorySemantics
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps

/-! # Original raw maps in the closed-fixed and copying diagram modes

The independent vertices and every original primitive-preserving H are fed
into the actual total-diagram constructor. The existing all-Hom equivalences
recover the entire original raw map on every edge.

Implementation notes: no completed functor is an input of either raw-data
constructor.
-/

universe u j hj
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite AlgebraicGeometry

section ClosedFixed
variable {K : Signature.{u}} (fixedData : Structure K)
  {J : Type j} [Category.{hj} J]
  (theories : J → ClosedFixedTheory K)
  (models : ∀ i, (theories i).fixedModels fixedData)
  (translations : ∀ {i l : J}, (i ⟶ l) → (theories i ⟶ theories l))
  (maps : ∀ {i l : J} (f : i ⟶ l),
    LiteralMixed.LawfulVariableMaps (translations f) fixedData (models i) (models l))

/-- Original closed-fixed vertices and raw H generate the actual diagram data in Setting 7.1. -/
def closedFixedPrimitiveDiagram :
    PrimitiveTotalDiagramData (J := J) (ClosedFixedTheory.actualTheorySemantics fixedData) where
  theory := theories
  model := models
  translation := translations
  state f := LiteralMixed.fixedHomEquiv (translations f) fixedData (models _) (models _) (maps f)

/-- Reading any generated closed-fixed edge returns the whole original raw variable family and its conditions. -/
theorem closedFixedPrimitiveDiagram_raw_edge {i l : J} (f : i ⟶ l) :
    (LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).symm
      ((closedFixedPrimitiveDiagram fixedData theories models translations maps).state f) = maps f :=
  (LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).symm_apply_apply (maps f)

/-- Every actual closed-fixed arrow is reconstructed by the same raw edge classifier, without an image restriction. -/
theorem closedFixedPrimitiveDiagram_all_states {i l : J} (f : i ⟶ l)
    (h : FixedModel.Hom (models i) ((ClosedFixedTheory.pullback fixedData (translations f)).obj (models l))) :
    LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)
      ((LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).symm h) = h :=
  (LiteralMixed.fixedHomEquiv (translations f) fixedData (models i) (models l)).apply_symm_apply h

/-- The generated state retains the original completed H at every sort and every original point. -/
theorem closedFixedPrimitiveDiagram_onSort {i l : J} (f : i ⟶ l)
    (s : (theories i).theory.signature.SortType) (x : (models i).model.obj.carrier s) :
    cast (ClosedFixedTheory.pullbackObj_carrier fixedData (translations f) (models l) s)
      ((FixedModel.Hom.modelHom ((closedFixedPrimitiveDiagram fixedData theories models translations maps).state f)).hom.onSort s x) =
      LiteralMixed.completeMaps (translations f) fixedData (models i) (models l) (maps f).val s x :=
  LiteralMixed.fixedHomEquiv_apply (translations f) fixedData (models i) (models l) (maps f) s x

end ClosedFixed

section Copying
variable (X : Scheme.{u}) {J : Type j} [Category.{hj} J]
  (theories : J → Theory.{u}) (models : ∀ i, CopyingTheory.Models (theories i) X)
  (translations : ∀ {i l : J}, (i ⟶ l) → Interpretation (theories i) (theories l))
  (maps : ∀ {i l : J} (f : i ⟶ l), CopyingTheory.PrimitiveModelMap (translations f) (models i) (models l))

/-- The copying mode uses its actual row on all original models over the chosen scheme. -/
abbrev copyingDiagramSemantics := (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor'

/-- Original sheaf models, interpretation representatives and primitive sheaf maps generate actual total data. -/
def copyingPrimitiveDiagram : PrimitiveTotalDiagramData (J := J) (copyingDiagramSemantics X) where
  theory := theories
  model := models
  translation f := Theory.ofInterpretation (translations f)
  state f := (maps f).toModelHom

/-- The entire original copying primitive map, including all its original preservation conditions, is recovered. -/
theorem copyingPrimitiveDiagram_raw_edge {i l : J} (f : i ⟶ l) :
    CopyingTheory.PrimitiveModelMap.ofModelHom
      ((copyingPrimitiveDiagram X theories models translations maps).state f) = maps f :=
  CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom (maps f)

/-- Every native copying H occurs, with the entire native arrow recovered in the opposite direction. -/
theorem copyingPrimitiveDiagram_all_states {i l : J} (f : i ⟶ l)
    (h : models i ⟶ (CopyingTheory.pullback (translations f) X).obj (models l)) :
    (CopyingTheory.PrimitiveModelMap.ofModelHom h).toModelHom = h :=
  CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom h

/-- Every edge preserves the whole original sheaf morphism at every sort, rather than only its global sections. -/
theorem copyingPrimitiveDiagram_onSort {i l : J} (f : i ⟶ l) (s) :
    ((copyingPrimitiveDiagram X theories models translations maps).state f).hom.onSort s = (maps f).val s := rfl

end Copying

end SHIGURE.ConstrainedChanges
