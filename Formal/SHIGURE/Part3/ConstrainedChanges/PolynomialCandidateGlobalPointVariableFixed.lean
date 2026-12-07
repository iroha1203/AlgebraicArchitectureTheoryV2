import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalPointVertexModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # Original variable fixed identifications of the descended diagram

For the original raw points this uses the generated local diagram with the
original edge-overlap squares and named path relations. Both specified
inverse edges are carried to the native execution diagram.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateVariableFixed
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- Both original named inverse equations construct an isomorphism in the
original execution category, using precisely the two original generators. -/
def inverseMarkIso (J : FiniteDiagramPresentation.{u}) (m : J.InverseMark) :
    (Quotient.functor J.NamedRelation).obj m.source ≅
      (Quotient.functor J.NamedRelation).obj m.target where
  hom := (Quotient.functor J.NamedRelation).map (Quiver.Hom.toPath m.hom)
  inv := (Quotient.functor J.NamedRelation).map (Quiver.Hom.toPath m.inv)
  hom_inv_id := by
    calc
      _ = (Quotient.functor J.NamedRelation).map
          ((Quiver.Hom.toPath m.hom).cons m.inv) :=
        ((Quotient.functor J.NamedRelation).map_comp
          (Quiver.Hom.toPath m.hom) (Quiver.Hom.toPath m.inv)).symm
      _ = (Quotient.functor J.NamedRelation).map Quiver.Path.nil :=
        CategoryTheory.Quotient.sound J.NamedRelation m.hom_inv
      _ = 𝟙 _ := (Quotient.functor J.NamedRelation).map_id m.source
  inv_hom_id := by
    calc
      _ = (Quotient.functor J.NamedRelation).map
          ((Quiver.Hom.toPath m.inv).cons m.hom) :=
        ((Quotient.functor J.NamedRelation).map_comp
          (Quiver.Hom.toPath m.inv) (Quiver.Hom.toPath m.hom)).symm
      _ = (Quotient.functor J.NamedRelation).map Quiver.Path.nil :=
        CategoryTheory.Quotient.sound J.NamedRelation m.inv_hom
      _ = 𝟙 _ := (Quotient.functor J.NamedRelation).map_id m.target

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
  (D : PolynomialCandidateLocalDiagram P cover) (law : D.Laws)

/-- C2's generated whole diagram carries the original variable fixed
identification, including its actual Theory isomorphism and both original H. -/
def generatedFixedIso (i : P.InverseName) :
    (D.descendedDiagram law).obj ((Quotient.functor P.shape.NamedRelation).obj (P.inverseMark i).source) ≅
      (D.descendedDiagram law).obj ((Quotient.functor P.shape.NamedRelation).obj (P.inverseMark i).target) :=
  (D.descendedDiagram law).mapIso (inverseMarkIso P.shape (P.inverseMark i))

/-- The generated variable fixed identification retains the original
forward mixed H, rather than replacing its state or Theory map by identity. -/
theorem generatedFixedIso_hom (i : P.InverseName) :
    (generatedFixedIso D law i).hom =
      (D.descendedEdges law).map (P.inverseMark i).hom := by
  change (D.descendedDiagram law).map
    ((Quotient.functor P.shape.NamedRelation).map (Quiver.Hom.toPath (P.inverseMark i).hom)) = _
  rw [D.descendedDiagram_map_path law]
  exact Paths.lift_toPath (D.descendedEdges law) (P.inverseMark i).hom

/-- The same construction retains the independently specified original
inverse mixed H and its Theory map as a whole native arrow. -/
theorem generatedFixedIso_inv (i : P.InverseName) :
    (generatedFixedIso D law i).inv =
      (D.descendedEdges law).map (P.inverseMark i).inv := by
  change (D.descendedDiagram law).map
    ((Quotient.functor P.shape.NamedRelation).map (Quiver.Hom.toPath (P.inverseMark i).inv)) = _
  rw [D.descendedDiagram_map_path law]
  exact Paths.lift_toPath (D.descendedEdges law) (P.inverseMark i).inv

end SHIGURE.ConstrainedChanges.PolynomialCandidateVariableFixed
