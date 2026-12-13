import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectFramed
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasLocusExample

/-! # Changing the Law list on the integral two-chart example

## Implementation notes

The prescribed sign is fixed throughout. Remove the doubling test
from the syntax read from the original admitted model. Separately,
dropping the failing equation allows that same independent model.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest

open AlgebraicGeometry CategoryTheory PolynomialCandidateIndexedExecution
  PolynomialSupportedTerminals DiagramLaws

/-- Drop just the single named equation, with no change of base. -/
private def noneKept (n : ℤ) (_ : Loops) (v : twoSignSpec.shape.Vertex) :
    Set ((stateLaws n).Name v) := ∅

/-- The very diagram excluded before dropping the Law is now admitted. -/
theorem admitted_after_drop :
    ¬ sheafLocus (fun _ => stateLaws 1) translations prescription original ∧
      sheafLocus (fun i => (stateLaws 1).select (noneKept 1 i))
        translations prescription original := by
  refine ⟨negative, twoSign_admits, ?_⟩
  intro v i
  exact False.elim i.property

local notation "laws₂" => fun _ : Loops => stateLaws 2
local notation "srcIndex" => index laws₂ translations
local notation "decl₂" => fun i => labels (stateLaws 2) (prescription i)

/-- The full word read from the independent integral model. -/
private def inputWord : FramedSyntax srcIndex decl₂ :=
  letI := independentLawfulGroupoid translations integral
  (syntaxSheafEquivalence laws₂ translations prescription).inverse.obj ⟨original, positive⟩

local notation "sm" => fun i => select (stateLaws 2) (noneKept 2 i)
local notation "d₁" => fun i => labels ((sm) i) (prescription i)

/-- Theorem 8.6. The new word on this example has the prescribed
matrix normal form over precisely the original translation index. -/
theorem selected_integral :
    letI := recordedMatrixGroupoid srcIndex decl₂
    letI := recordedMatrixGroupoid (index sm translations) d₁
    (framedNormalForm (index sm translations) d₁).obj
      ((selectFramed laws₂ translations prescription (noneKept 2)).obj inputWord) =
    selectRecorded laws₂ prescription (noneKept 2) ((framedNormalForm srcIndex decl₂).obj inputWord) :=
  selectFramed_obj laws₂ translations prescription (noneKept 2) inputWord

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest
