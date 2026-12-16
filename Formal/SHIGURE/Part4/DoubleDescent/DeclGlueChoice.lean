import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueTransport
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsTransition

/-! # Choosing a carrier and an interpretation for each declaration -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P}
variable (K : DeclarationCover U) (D : Inclusion.Data (presheaf R) K.piece)

/-- A sort is recovered from any one occurrence of that sort. -/
def carriers : Family C U :=
  fun s h => (pieceModel R K D (K.index h)).carrier s (K.mem_index h)

/-- The chosen carrier is identified with each given occurrence. -/
def identify (i : K.Index) (s : P.signature.SortType) (h : Declaration.sort s ∈ (K.piece i).declarations) :
    carriers R K D s (K.subset i h) ≅ (pieceModel R K D i).carrier s h :=
  transition R K D s h (K.mem_index (K.subset i h))

/-- Each local interpretation is moved to the chosen carriers on exactly its scope. -/
def toChosen (i : K.Index) (d : Declaration P) (h : d ∈ (K.piece i).declarations)
    (s : P.signature.SortType) (k : Declaration.sort s ∈ (scope d).declarations) :
    (pieceModel R K D i).carrier s (inside h k) ≅ carriers R K D s (K.subset i (inside h k)) :=
  (identify R K D i s (inside h k)).symm

/-- Interpret a primitive in one piece that contains all of its references. -/
def global (M : Transport R) : Model R U where
  carrier := carriers R K D
  value d h := M.move d (toChosen R K D (K.index h) d (K.mem_index h))
    ((pieceModel R K D (K.index h)).value d (K.mem_index h))

/-- The comparisons are compatible with the prescribed transitions. -/
theorem identify_comp (i j : K.Index) (s : P.signature.SortType)
    (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    (identify R K D j s hj).hom ≫ (transition R K D s hi hj).hom =
      (identify R K D i s hi).hom :=
  transition_comp R K D s hi hj (K.mem_index (K.subset j hj))

end SHIGURE.DeclFields
