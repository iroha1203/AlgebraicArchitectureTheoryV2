import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientRecordIsoTools
import Mathlib.CategoryTheory.Types.Basic

/-! # Counterexamples for the coefficient square and its readouts -/

namespace SHIGURE.ConstrainedChanges
open CategoryTheory

/-- Index the negative example by one object so its sole comparison is an identity. -/
private abbrev OneObject := Discrete PUnit

/-- Name the vertex at which both failed conditions are evaluated. -/
private def point : OneObject := Discrete.mk PUnit.unit

/-- Use Bool as the common source and target carrier of the displayed square. -/
private abbrev boolDiagram : OneObject ⥤ Type := (Functor.const OneObject).obj Bool

/-- Read the same constant Bool diagram from each original record. -/
private def boolRecords : OneObject ⥤ Core (OneObject ⥤ Type) :=
  (Functor.const OneObject).obj (Core.mk boolDiagram)

/-- Use the genuine identity coefficient leg at the original Bool diagram. -/
private def boolComponent (_ : OneObject) : boolDiagram ≅ boolDiagram ⋙ 𝟭 (Type) :=
  boolDiagram.rightUnitor.symm

/-- Replace only the bottom readout by negation while keeping its original endpoint types. -/
private def flippedBottomSquare : CoreDiagramCoefficientSquare OneObject OneObject Type where
  sourceObj _ _ := Bool
  targetObj _ _ := Bool
  top _ _ _ _ := 𝟙 Bool
  bottom _ _ _ _ := asHom Bool.not
  side _ _ := 𝟙 Bool

/-- Replacing the bottom identity by negation prevents the square from commuting. -/
theorem flippedBottomSquare_not_commutes : ¬ flippedBottomSquare.Commutes := by
  intro commutes
  have square := commutes point point (𝟙 point) point
  change (id : Bool → Bool) = Bool.not at square
  exact Bool.false_ne_true (congrFun square false)

/-- The same bottom arrow differs from the actual record map at the sole vertex. -/
theorem flippedBottomSquare_not_readouts :
    ¬ CoreDiagramCoefficientReadouts (𝟭 OneObject) boolRecords boolRecords (𝟭 (Type))
      boolComponent flippedBottomSquare := by
  intro readouts
  have bottom := readouts.bottomReadout point point (𝟙 point) point
  change HEq (id : Bool → Bool) Bool.not at bottom
  exact Bool.false_ne_true (congrFun (eq_of_heq bottom) false)

end SHIGURE.ConstrainedChanges
