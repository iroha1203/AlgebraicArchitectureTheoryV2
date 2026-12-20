import Formal.SHIGURE.Part6.RepairObservation.Strata.Screen

/-! # The three consistency branches on constant equations

## Implementation notes

Take the known equation 0 = a and correction equation 0 = b. These two
independent constants display all branches of Theorem 21.12 and separate
empty input from impossible input even at identical query costs.
-/

noncomputable section
namespace SHIGURE.RepairCharts.Constants

open Matrix Query.Decision

variable {k : Type*} [Field k] (a b : k)

/-- The known and correction equations have independent constant columns. -/
def system : Equations k Unit Unit Unit Unit Unit :=
  ⟨0, fun _ => a, 0, fun _ => b, 0, 0⟩

/-- The known equations only test a. -/
theorem input (v : Unit → k) : v ∈ (system a b).inputs ↔ a = 0 := by
  change (0 : Matrix Unit Unit k) *ᵥ v = (fun _ => a) ↔ _
  rw [zero_mulVec]
  exact ⟨fun h => (congrFun h ()).symm, fun h => h ▸ rfl⟩

/-- The correction system only tests b. -/
theorem soluble (v : Unit → k) : (system a b).problem.Solvable v ↔ b = 0 := by
  change (∃ h, (0 : Matrix Unit Unit k) *ᵥ h =
    (fun _ => b) + (0 : Matrix Unit Unit k) *ᵥ v) ↔ _
  simp only [zero_mulVec, add_zero]
  constructor
  · rintro ⟨_, h⟩
    exact (congrFun h ()).symm
  · intro h
    exact ⟨0, h ▸ rfl⟩

/-- The first test already fails at a = 1, even with zero repair constant. -/
theorem empty (k : Type*) [Field k] : (system (1 : k) 0).ranks.state = .empty :=
  (Equations.empty_iff _).mpr ⟨fun x => one_ne_zero ((input _ _ x.val).mp x.property)⟩

/-- At a = 0, b = 1 every vector is an input and none can be repaired. -/
theorem impossible (k : Type*) [Field k] : (system (0 : k) 1).ranks.state = .impossible :=
  (Equations.impossible_iff _).mpr
    ⟨⟨⟨0, (input _ _ _).mpr rfl⟩⟩, fun x hx => one_ne_zero ((soluble _ _ x.val).mp hx)⟩

/-- With both constants zero there are soluble inputs. -/
theorem feasible (k : Type*) [Field k] : (system (0 : k) 0).ranks.state = .soluble :=
  (Equations.soluble_iff _).mpr ⟨⟨0, (input _ _ _).mpr rfl⟩, (soluble _ _ _).mpr rfl⟩

/-- Keeping the input family fixed, the repair constant alone can
change feasibility. Empty input fails the same predicate. -/
theorem feasible_pair (k : Type*) [Field k] :
    (system (0 : k) 0).Feasible ∧ ¬ (system (0 : k) 1).Feasible ∧
      ¬ (system (1 : k) 0).Feasible := by
  refine ⟨(Equations.soluble_iff _).mp (feasible k), ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ((Equations.impossible_iff _).mp (impossible k)).2 x hx
  · rintro ⟨x, _⟩
    exact ((Equations.empty_iff _).mp (empty k)).false x

/-- At identical zero costs the empty branch has no observations, while
the impossible branch has an attained value even for an empty question set. -/
theorem contrast (k : Type*) [Field k] :
    let row := fun (_ _ : Unit) => ()
    let X := system (1 : k) 0
    let Y := system (0 : k) 1
    X.costs row = (0, 0) ∧ Y.costs row = (0, 0) ∧
    Set.range (observe (X.ask row) ∅) = ∅ ∧
      (Set.range (observe (Y.ask row) ∅)).Nonempty := by
  intro row X Y
  obtain ⟨_, _, cx, hx⟩ := X.empty_fiber row ∅ (empty k)
  obtain ⟨_, _, cy, hy⟩ := Y.impossible_fiber row ∅ (impossible k)
  exact ⟨cx, cy, hx, hy⟩

end SHIGURE.RepairCharts.Constants
