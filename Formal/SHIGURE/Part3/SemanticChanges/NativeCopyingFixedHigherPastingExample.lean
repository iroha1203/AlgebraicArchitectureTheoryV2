import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCoefficientModFourReduction
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedMixedObservationExample
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedRawCoefficientPasting
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedRawInterchangeUnits

/-! # Higher pasting of the original observation edge through reduction modulo four and two -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.HigherPastingExample

open AlgebraicGeometry CategoryTheory Opposite
open ObservationFixture (base chosen data names oneEdgePath)
open ObservationSortContext (sharedNames support)
open MixedObservationExample (ComponentEvaluation)
open SHIGURE.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples (modTwoBase)
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients (modFourToModTwo)

/-- The intermediate affine coefficient scheme in the actual two-step reduction. -/
private abbrev modFourBase := Spec (CommRingCat.of (ZMod 4))

/-- The first coefficient map is the actual reduction from integers modulo four. -/
def reduceToFour : modFourBase ⟶ base := Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 4)))

/-- The second coefficient map uses the existing nonflat reduction from residues modulo four. -/
def reduceToTwo : modTwoBase ⟶ modFourBase := Spec.map (CommRingCat.ofHom modFourToModTwo.toRingHom)

/-- The original one-edge fixed path type before restricting declarations. -/
private abbrev OriginalPath := FixedRawPaths chosen names (R := op base) data 1
/-- The fixed one-edge path type with exactly the retained declarations. -/
private abbrev SupportedPath := FixedRawPaths chosen (sharedNames true) (R := op base) data 1

/-- Apply the equality of both complete comparison routes at the original raw path. -/
private def atOriginalPath {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} {α β : F ≅ G} (X : C) (h : α = β) :
    ComponentEvaluation (F.obj X) (G.obj X) :=
  ⟨α.app X, β.app X, congrArg (fun e => e.app X) h⟩

/-- Read the two actual raw comparison pastes on the same original path. -/
private def evaluateTower {S T : Schemeᵒᵖ} (b : op base ⟶ S) (c : S ⟶ T) :=
  let intermediate := Copying.restrictStructure b.unop data
  let target := Copying.restrictStructure c.unop intermediate
  atOriginalPath (C := OriginalPath)
    (E := FixedRawPaths chosen (sharedNames true) (R := T) target 1) oneEdgePath
    (fixedCoefficientContextPaths_coefficientComposition chosen
      (R := op base) (S := S) (T := T) support b c
      (A := data) (B := intermediate) (C := target) rfl rfl 1)

/-- Pasting both real coefficient changes with the proper declaration restriction compares the same full original path. -/
def mixedCoefficientTower := evaluateTower reduceToFour.op reduceToTwo.op

/-- The two mixed pastings have the same whole comparison component at the original path. -/
theorem mixedCoefficientTower_agrees :
    let c := mixedCoefficientTower
    c.raw = c.native :=
  ComponentEvaluation.agrees mixedCoefficientTower

/-- The coefficient unit commutes with the proper declaration restriction on the same original path. -/
def mixedCoefficientUnit :=
  atOriginalPath (C := OriginalPath) (E := SupportedPath) oneEdgePath
    (fixedCoefficientContextPaths_coefficientUnit chosen (R := op base) support data 1)

/-- The two unit paths give identical comparisons at the original observation edge. -/
theorem mixedCoefficientUnit_agrees :
    let c := mixedCoefficientUnit
    c.raw = c.native :=
  ComponentEvaluation.agrees mixedCoefficientUnit

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.HigherPastingExample
