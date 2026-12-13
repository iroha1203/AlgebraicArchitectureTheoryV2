import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalCandidateEvaluatedTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFullTransport

/-! # Lifting conditional solutions from the specified presentation

## Implementation notes

The source of recovery uses the given generated objects. Its
transport is built from the comparison of the original endpoint
and the fixed point before imposing the evaluation condition.
-/

universe b h v u w z v' u' s
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {B : Type b} [Category.{h} B]
    (C : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
    [∀ a : B, IsGroupoid (C.obj ⟨a⟩)]
    (M : Pseudofunctor (LocallyDiscrete B) Cat.{w,z})
    (F : FamilyComparison C (modelComparisonFamily M))
    (point : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily M))
    (E : B ⥤ Type s) (V : Subfunctor E)
    (ev : FamilyComparison (endpointChangeFamily C (modelComparisonFamily M) F (fixedModelPoint point))
      (discreteValueFamily E))

/-- Use all original arrows in the record groupoid of Construction 8.8. -/
local instance solutionRecordGroupoid (a : B) : Groupoid (C.obj ⟨a⟩) :=
  Groupoid.ofIsGroupoid

local notation "a₀" => Discrete.mk PUnit.unit
local notation "pt" => (fun i => CategoryTheory.Functor.obj (point.app i) a₀)
local notation "sol" => conditionalChangeFamily C (modelComparisonFamily M) F (fixedModelPoint point) E V ev

variable (P : B → Type u') [∀ a, Groupoid.{v'} (P a)]
    (e : ∀ a, P a ≌ C.obj ⟨a⟩)

/-- Corollary 8.9. Present exactly the solutions at a base object
using the given independent record equivalence. -/
def presentedSolutions (a : B) :=
  Cat.of (EvaluatedFiber
    (candidateEndpointComparison (e a) (F.app a) (pt a) ⋙ ev.app a) (V.obj a))

/-- Corollary 8.9. The equivalence on the generated solutions
keeps the original fixed identification and subset witness. -/
def presentSolutions (a : B) :
    presentedSolutions C M F point E V ev P e a ≌ (sol).obj ⟨a⟩ :=
  (evaluatedRecoveryOver (e a) (F.app a) (pt a) (ev.app a) (V.obj a)).val

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
