import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalPresentedSolutions

/-! # The selected coefficient action on conditional syntax

## Implementation notes

Use the original record square and the endpoint identification
before taking the inverse image of the given subfunctor. This
keeps the prescribed syntax action on each generator.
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

variable (P : B → Type u') [∀ a, Groupoid.{v'} (P a)]
    (e : ∀ a, P a ≌ C.obj ⟨a⟩)
    (K : ∀ {a b : B}, (a ⟶ b) → P a ⥤ P b)
    (square : ∀ {a b : B} (f : a ⟶ b),
      K f ⋙ (e b).functor ≅ (e a).functor ⋙ (C.map f.toLoc).toFunctor)

local notation "D" => presentedSolutions C M F point E V ev P e
variable {a b : B} (f : a ⟶ b)

/-- Corollary 8.9. Apply the given candidate action on the two
fibers of Construction 8.8, retaining the change of the value. -/
def presentedSolutionMap : D a ⥤ D b := by
  let L := (C.map f.toLoc).toFunctor
  let N := ((modelComparisonFamily M).map f.toLoc).toFunctor
  let δ := ((point.naturality f).app a₀).symm
  let c := candidateEndpointTransportCell (e a) (e b) (K f) L N
    (F.app a) (F.app b) (square f) (F.naturality f)
  let v := candidateTransportEvaluation (e a) (e b) (K f) L N
    (F.app a) (F.app b) (square f) (F.naturality f) (pt a) (pt b) δ
    (ev.app a) (ev.app b) (E.map f) (ev.naturality f)
  exact conditionalFiberMap (K f) N c (pt a) (pt b) δ (E.map f) (V.obj a) (V.obj b)
    (fun _ h => V.map f h)
    (candidateEndpointComparison (e a) (F.app a) (pt a) ⋙ ev.app a)
    (candidateEndpointComparison (e b) (F.app b) (pt b) ⋙ ev.app b) v

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
