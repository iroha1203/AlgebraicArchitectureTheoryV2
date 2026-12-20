import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.GroupAlgorithm
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-! # The two-element group on one point and on itself

## Implementation notes

The example in the proof of Theorem 20.7(3) uses the trivial action
on a singleton. Its comparison case uses left multiplication on the
same group. Writing the additive group of `Fin 2` multiplicatively lets
both computations use the same subgroup and explicit rows.
-/

namespace SHIGURE.Query.Decision.Action.Examples

/-- §20.4. The cyclic group of order two in multiplicative notation. -/
abbrev Two := Multiplicative (Fin 2)

/-- §20.4. The nonidentity element, represented by one modulo two. -/
def flip : Two := Multiplicative.ofAdd 1

/-- §20.4. The trivial action on the unique point. -/
local instance onPoint : MulAction Two Unit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- §20.4. The compatibility column marks exactly the identity row. -/
local instance testIdentity : DecidablePred (· ∈ (⊥ : Subgroup Two)) :=
  fun g => inferInstanceAs (Decidable (g = 1))

/-- §20.4. The listed two rows exhaust the group. -/
theorem two_rows (g : Two) : g ∈ [1, flip] :=
  (by decide : ∀ a : Fin 2, a ∈ [0, 1]) g.toAdd

/-- §20.4. The same affirmative output succeeds at the identity and fails
at the incompatible element. In particular the two rows are distinct. -/
theorem membership_pair :
    membership (⊥ : Subgroup Two) 1 true ∧ ¬ membership (⊥ : Subgroup Two) flip true ∧
      flip ≠ 1 := by
  have h : flip ≠ 1 := by decide
  exact ⟨⟨fun _ => Subgroup.one_mem _, fun _ => rfl⟩,
    fun k => h (Subgroup.mem_bot.mp (k.mp rfl)), h⟩

/-- Theorem 20.7(3), singleton example. The actual finite search returns
the incompatible element as witness. -/
theorem solve_singleton : solve (⊥ : Subgroup Two) [1, flip] [()] = .inl flip := by
  have fail : minimum (⊥ : Subgroup Two) [1, flip] [()] = none := by decide
  have found : obstruction (⊥ : Subgroup Two) [1, flip] [()].toFinset = some flip := by decide
  rw [solve, fail, found]
  rfl

/-- Theorem 20.7(3). No procedure can decide membership under the trivial
action, since even the whole space has an incompatible pointwise fixer. -/
theorem singleton_impossible :
    flip ∈ fixingSubgroup Two (Set.univ : Set Unit) ∧
      flip ∉ (⊥ : Subgroup Two) ∧
      adaptiveCount (imageAt Two Unit) (membership ⊥) = ⊤ ∧
      ¬ ∃ r, Correct (imageAt Two Unit) (membership ⊥) r := by
  obtain ⟨h, k, _, e⟩ := solve_negative two_rows (fun x => by cases x; exact List.mem_cons_self)
    solve_singleton
  exact ⟨h, k, e⟩

/-- Comparison for Theorem 20.7(3). Left multiplication distinguishes the
same two rows and the finite search produces a one-query procedure. -/
theorem solve_regular :
    solve (⊥ : Subgroup Two) [1, flip] [1, flip] =
      .inr ([1], procedure ⊥ [1, flip] [1]) := by
  have ok : minimum (⊥ : Subgroup Two) [1, flip] [1, flip] = some [1] := by decide
  rw [solve, ok]

/-- Comparison for Theorem 20.7(3). One query is optimal even among
adaptive procedures and its generated classifier gives both actual answers. -/
theorem regular_optimal :
    adaptiveCount (imageAt Two Two) (membership ⊥) = 1 ∧
      Correct (imageAt Two Two) (membership ⊥) (procedure ⊥ [1, flip] [1]) ∧
      execute (procedure ⊥ [1, flip] [1]) (fun x : Two => (1 : Two) • x) [] 1 = some true ∧
      execute (procedure ⊥ [1, flip] [1]) (fun x : Two => flip • x) [] 1 = some false := by
  obtain ⟨_, _, _, h, e, _, run⟩ := solve_positive two_rows two_rows solve_regular
  exact ⟨e.symm, h, run 1, run flip⟩

end SHIGURE.Query.Decision.Action.Examples
