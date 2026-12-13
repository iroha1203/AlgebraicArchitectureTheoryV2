import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSolutionTransport

/-! # Reading the specified action under the coherent lift

## Implementation notes

Use the two actual projections on conditional candidates.
The action before recovery is specified on the given words.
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

variable (P : B → Type u') [∀ a, Groupoid.{v'} (P a)]
    (e : ∀ a, P a ≌ C.obj ⟨a⟩)
    (K : ∀ {a b : B}, (a ⟶ b) → P a ⥤ P b)
    (square : ∀ {a b : B} (f : a ⟶ b),
      K f ⋙ (e b).functor ≅ (e a).functor ⋙ (C.map f.toLoc).toFunctor)

local notation "D" => presentedSolutions C M F point E V ev P e
local notation "move" => presentedSolutionMap C M F point E V ev P e (fun g => K g) (fun g => square g)
variable {a b : B} (f : a ⟶ b)

local notation "t" => solutionTransport C M F point E V ev P e (fun g => K g) (fun g => square g)

/-- Corollary 8.9. The coherent lift has exactly the one-step
map on solutions, including both comparison components. -/
theorem solutionTransport_map :
    ((t).family.map f.toLoc).toFunctor = move f := rfl

/-- The underlying comparison word of a solution after a change
is given by the chosen action of Theorem 8.6. -/
theorem presentedSolution_word {x y : D a} (m : x ⟶ y) :
    ((move f).map m).fst.fst = (K f).map m.fst.fst := rfl

/-- The subset witness of Construction 8.8 is sent by the
given map of the subfunctor, independently of the chosen word. -/
theorem presentedSolution_value (x : D a) :
    ((move f).obj x).snd.as = V.toFunctor.map f x.snd.as := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
