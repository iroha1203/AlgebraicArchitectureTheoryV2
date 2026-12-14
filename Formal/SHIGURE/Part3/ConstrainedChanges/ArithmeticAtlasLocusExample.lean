import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasResult
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafChange
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignLocus

/-! # An independent integral object in the actual arithmetic sheaf locus

## Implementation notes

Use the translation group with nonidentity loops of the original
marked example. The counit tests recovery inside the independent locus.
The failed equation is detected there before constructing any records.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest

open AlgebraicGeometry CategoryTheory PolynomialCandidateIndexedExecution
  PolynomialSupportedTerminals DiagramLaws

/-- The original translation group includes the swap on two letters. -/
abbrev Loops := SingleObj (Equiv.Perm Bool)

/-- All original theory and named data are constant over these loops. -/
abbrev translations := constantOriginalDiagramIndex twoSignSpec Loops

/-- Test data for Theorem 8.6. Holding the two-sign declaration fixed across translation loops
isolates the effect of changing the scalar Law from two to one. -/
abbrev prescription (_ : Loops) := twoSignDeclaration false

/-- The independent model before either test at the original index. -/
abbrev original : Σ _ : Loops, {A : IndependentMarkedDiagram twoSignSpec integral // A.OriginalRelations} :=
  ⟨SingleObj.star _, twoSignDiagram, twoSignRelations⟩

/-- The actual independent diagram belongs to the locus for coefficient two. -/
theorem positive : sheafLocus (fun _ => stateLaws 2) translations prescription original :=
  ⟨twoSign_admits, stateLaws_sheaf.1⟩

/-- Keep all the same data and change only the scalar in Definition 6.1. -/
theorem negative : ¬ sheafLocus (fun _ => stateLaws 1) translations prescription original :=
  fun h => stateLaws_sheaf.2 h.2

/-- The full syntax of Theorem 8.6 recovers this marked diagram up
to a comparison in the independent locus. -/
def recovery :=
  letI := independentLawfulGroupoid translations integral
  (syntaxSheafEquivalence (fun _ => stateLaws 2) translations prescription).counitIso.app
    ⟨original, positive⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest
