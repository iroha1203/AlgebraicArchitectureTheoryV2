import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalPresentedSolutionSquare

/-! # Coherent transport on the generated conditional solutions

## Implementation notes

Lift the actual unit and compositor through the fully faithful
conditional recovery. This uses the same transport construction
as for the words and matrices of Theorem 8.6.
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

attribute [local instance] solutionRecordGroupoid

local notation "sol" => conditionalChangeFamily C (modelComparisonFamily M) F (fixedModelPoint point) E V ev

variable (P : B → Type u') [∀ a, Groupoid.{v'} (P a)]
    (e : ∀ a, P a ≌ C.obj ⟨a⟩)
    (K : ∀ {a b : B}, (a ⟶ b) → P a ⥤ P b)
    (square : ∀ {a b : B} (f : a ⟶ b),
      K f ⋙ (e b).functor ≅ (e a).functor ⋙ (C.map f.toLoc).toFunctor)

local notation "D" => presentedSolutions C M F point E V ev P e
local notation "R" => presentSolutions C M F point E V ev P e
local notation "move" => presentedSolutionMap C M F point E V ev P e (fun g => K g) (fun g => square g)

/-- Corollary 8.9. The given one-step solution squares determine
the unit and compositor on the prescribed syntax transports. -/
def solutionTransport : FaithfulTransport sol D :=
  FaithfulTransport.ofFullyFaithful sol D (fun a => (R a).functor)
    (fun a => (R a).fullyFaithfulFunctor)
    (fun f => move f)
    (fun f => presentedSolutionSquare C M F point E V ev P e (fun g => K g) (fun g => square g) f)

/-- The solution comparison of Corollary 8.9 acts by equivalences
on each fiber and respects the semantic unit and composition. -/
def solutionEvaluation :=
  (solutionTransport C M F point E V ev P e (fun g => K g) (fun g => square g)).comparison

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
