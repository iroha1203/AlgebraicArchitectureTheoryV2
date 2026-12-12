import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFamilyPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInverseSign

/-! # A full inverse family before and after reduction

## Implementation notes

The two prescribed signs use the same original diagram.
The negative sign forces a nonunit on an allowed test of D(3).
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

open PrimitiveDiagramCoefficientContextExamples

/-- The test scheme for the nonflat coefficient change in Theorem 8.6. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction

/-- The given reduction of the integer model of Definition 8.5. -/
private def modTwo : special ⟶ integral := Over.homMk reduction (Category.comp_id _)

open IndependentMarkedDiagram

local notation "pos" => twoSignDeclaration false
local notation "neg" => twoSignDeclaration true

/-- Theorem 8.6. Only the positive prescription in Definition 8.5
supports an entire inverse family on the original diagram. -/
theorem twoSign_inverseFamily :
    Nonempty (twoSignDiagram.InverseFamily pos) ∧
      ¬ Nonempty (twoSignDiagram.InverseFamily neg) := by
  refine ⟨⟨twoSignDiagram.recoveredInverses pos (twoSignInvariant false) twoSign_admits⟩, ?_⟩
  rintro ⟨w⟩
  exact twoSign_no_inverse_records (fun R _ q a h => ⟨w R q a h⟩)

/-- Theorem 8.6. Pulling all the positive records through the
nonflat reduction gives the same family as descent after reduction. -/
theorem twoSign_inverseFamily_modTwo :
    ¬ Flat modTwo.left ∧
      twoSignDiagram.pullInverseFamily modTwo pos
          (twoSignDiagram.recoveredInverses pos (twoSignInvariant false) twoSign_admits) =
        (twoSignDiagram.pullback modTwo).recoveredInverses
          (OriginalExtraCoordinates.pullback modTwo pos)
          (twoSignDiagram.allowedExtrasInvariant_pullback modTwo pos (twoSignInvariant false))
          twoSign_modTwo_admits.2 :=
  ⟨twoSign_modTwo_admits.1,
    twoSignDiagram.recoveredInverses_pullback modTwo pos (twoSignInvariant false) twoSign_admits⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
