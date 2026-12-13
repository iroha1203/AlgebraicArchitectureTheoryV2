import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasExample
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasAdmission
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignInverseFamily

/-! # Arithmetic equations and the prescribed state on the same two charts

## Implementation notes

Keep the marked model over the integers fixed. Vary the Law and the
prescribed scalar separately so that a failed unit cannot be mistaken
for a failed vertex equation.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory IndependentMarkedDiagram
open PrimitiveDiagramCoefficientContextExamples

/-- The compiled arithmetic test admits the original positive presentation. -/
theorem two_admits :
    ((stateLaws 2).mark twoSignDiagram).admitsMarkedAtlas
      ((stateLaws 2).labels (twoSignDeclaration false)) :=
  ((stateLaws 2).admits_iff _ _).mpr ⟨twoSign_admits, stateLaws_sheaf.1⟩

/-- Keep the same admitted scalar sections and change only the arithmetic Law. -/
theorem one_rejected :
    ¬ ((stateLaws 1).mark twoSignDiagram).admitsMarkedAtlas
      ((stateLaws 1).labels (twoSignDeclaration false)) :=
  fun h => stateLaws_sheaf.2 (((stateLaws 1).admits_iff _ _).mp h).2

/-- Keep the successful Law and change only the prescribed sign. -/
theorem two_rejected :
    ¬ ((stateLaws 2).mark twoSignDiagram).admitsMarkedAtlas
      ((stateLaws 2).labels (twoSignDeclaration true)) :=
  fun h => twoSign_rejects (((stateLaws 2).admits_iff _ _).mp h).1

/-- The target test scheme for the nonflat specialization of Theorem 8.6. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction
/-- Reduction of the given integral diagram along the original scheme map. -/
private def modTwo : special ⟶ integral := Over.homMk reduction (Category.comp_id _)

/-- Theorem 8.6 with the arithmetic equation present. On reduction modulo
two the family of inverses from the original diagram is recovered exactly. -/
theorem two_modTwo :
    let A := (stateLaws 2).mark twoSignDiagram
    let d := (stateLaws 2).labels (twoSignDeclaration false)
    let stable := (stateLaws 2).frames_invariant twoSignDiagram _ (twoSignInvariant false)
    ¬ Flat modTwo.left ∧
      A.pullInverseFamily modTwo d (A.recoveredInverses d stable two_admits) =
      (A.pullback modTwo).recoveredInverses (d.pullback modTwo)
        (A.allowedExtrasInvariant_pullback modTwo d stable)
        (A.admitsMarkedAtlas_pullback modTwo d two_admits) :=
  ⟨twoSign_modTwo_admits.1,
    ((stateLaws 2).mark twoSignDiagram).recoveredInverses_pullback modTwo _
      ((stateLaws 2).frames_invariant twoSignDiagram _ (twoSignInvariant false)) two_admits⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
