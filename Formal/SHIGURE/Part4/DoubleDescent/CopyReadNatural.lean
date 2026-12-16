import Formal.SHIGURE.Part4.DoubleDescent.CopyReadRestriction
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadPoint

/-! # Naturality of the restriction comparison on all retained carriers -/

noncomputable section
namespace SHIGURE.CopyRead
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

/-- Copy both objects and arrows on the selected signature. -/
def functorToSheaves (S : Scheme.{u}) (U : DeclarationContext P) :
    Models U ⥤ SheafStructure (signature U) (Scheme.zariskiTopology.over S) where
  obj := copied S
  map := lift S
  map_id := lift_id S
  map_comp := lift_comp S

/-- The restriction identifications commute with every native arrow, including
arrows that collapse distinct labels. -/
def natural (S : Scheme.{u}) (h : V ≤ U) :
    DeclarationContext.res h ⋙ functorToSheaves S V ≅
      functorToSheaves S U ⋙ restrictDeclarationsFunctor S (namesOfLE h) :=
  NatIso.ofComponents (restriction S h) (by
    intro A B f
    apply SheafStructure.Hom.ext
    funext s
    change (lift S ((DeclarationContext.res h).map f)).onSort s ≫ (restriction S h B).hom.onSort s =
      (restriction S h A).hom.onSort s ≫ (lift S f).onSort ((namesOfLE h).onSort s)
    rw [lift_onSort, restriction_hom, restriction_hom, lift_onSort]
    apply ConstSplit.ext
    intro t
    rw [ConstSplit.read_comp, ConstSplit.read_comp, ConstSplit.read_constant,
      ConstSplit.read_constant, ConstSplit.read_constant, ConstSplit.read_constant]
    funext z
    simp only [Function.comp_apply, res_onSort, selectedMap_apply, cast_cast, cast_eq]
    rfl)

end SHIGURE.CopyRead
