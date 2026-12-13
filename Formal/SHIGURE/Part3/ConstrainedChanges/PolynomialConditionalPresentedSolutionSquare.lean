import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalPresentedSolutionMap

/-! # Naturality over the full semantic two-fiber product

## Implementation notes

The actual transport is a pair of categorical pullback maps.
Use the comparison on the endpoint fiber and the original
evaluation square to identify both orders of recovery.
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

local notation "a₀" => Discrete.mk PUnit.unit
local notation "pt" => (fun i => CategoryTheory.Functor.obj (point.app i) a₀)
local notation "sol" => conditionalChangeFamily C (modelComparisonFamily M) F (fixedModelPoint point) E V ev

variable (P : B → Type u') [∀ a, Groupoid.{v'} (P a)]
    (e : ∀ a, P a ≌ C.obj ⟨a⟩)
    (K : ∀ {a b : B}, (a ⟶ b) → P a ⥤ P b)
    (square : ∀ {a b : B} (f : a ⟶ b),
      K f ⋙ (e b).functor ≅ (e a).functor ⋙ (C.map f.toLoc).toFunctor)

local notation "R" => presentSolutions C M F point E V ev P e
local notation "move" => presentedSolutionMap C M F point E V ev P e (fun g => K g) (fun g => square g)
variable {a b : B} (f : a ⟶ b)

/-- Corollary 8.9. Recovery and the prescribed action on candidate
solutions commute with the original family of equation (8.1). -/
def presentedSolutionSquare :
    move f ⋙ (R b).functor ≅ (R a).functor ⋙ ((sol).map f.toLoc).toFunctor :=
  candidateConditionalComparison_transport (e a) (e b) (K f) (C.map f.toLoc).toFunctor
    ((modelComparisonFamily M).map f.toLoc).toFunctor (F.app a) (F.app b)
    (square f) (F.naturality f) (pt a) (pt b) ((point.naturality f).app a₀).symm
    (ev.app a) (ev.app b) (E.map f) (ev.naturality f)
    (V.obj a) (V.obj b) (fun _ h => V.map f h)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
