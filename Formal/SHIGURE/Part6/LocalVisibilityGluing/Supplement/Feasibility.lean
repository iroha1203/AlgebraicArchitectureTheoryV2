import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Certificate
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Enumeration
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Scan

/-! # Testing a selection against the finite separation table

Theorem 20.25, effective form of (20.9).

## Implementation notes

The same finite-list scan as in the matrix reduction retains a missed
failure rather than only reporting a negative test. Here its rows are
the finite list of initial failures. The positive branch uses exhaustion
of the list and the hitting theorem.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))
variable (T : Table X)
variable [∀ i, DecidableEq (Z i)] [∀ i, DecidableEq (M.initial.localValue i)]
variable [Fintype E] [∀ d, DecidableEq (W d)] [∀ d, DecidableEq (M.initial.sharedValue d)]
variable [DecidableEq I] [∀ i, DecidablePred (· ∈ ok i)]
variable [∀ j i, DecidableEq ((M.extra j).localValue i)]
variable [∀ j d, DecidableEq ((M.extra j).sharedValue d)]
variable [Fintype J]

/-- Enumerate all initial failures together with their separation sets. -/
def separationTable : List (M.Failure e ok × Finset J) :=
  (M.failures e ok T).map fun b => (b, M.separators b)

/-- Every failure occurs with exactly its correct separation set. -/
theorem mem_separationTable (b : M.Failure e ok) (t : Finset J) :
    (b, t) ∈ M.separationTable e ok T ↔ t = M.separators b := by
  rw [separationTable, List.mem_map]
  constructor
  · rintro ⟨b', _, he⟩
    exact (congrArg Prod.snd he).symm.trans
      (congrArg (fun x => M.separators x) (congrArg Prod.fst he))
  · rintro rfl
    exact ⟨b, M.mem_failures e ok T b, rfl⟩

variable [DecidableEq J]

/-- Decide (20.9) or return the actual pair or tuple whose separation
set was missed by the selected readings. -/
def checkTable (s : Finset J) : M.Sufficient e ok s ⊕' M.Residual e ok s :=
  match Smith.inspectAll (M.failures e ok T) (M.mem_failures e ok T)
      (fun b => (s ∩ M.separators b).Nonempty) with
  | .inl h => .inl ((M.sufficient_iff_hits e ok s).mpr h)
  | .inr b => .inr ⟨b.val, fun hs => b.property ((M.hit_iff s b.val).mpr hs)⟩

/-- Computable predicate for optimization over the table of initial failures. -/
def tableDecision : DecidablePred (M.Sufficient e ok) :=
  fun s => M.decisionOfCheck e ok s (M.checkTable e ok T s)

/-- Success of the finite scan is necessary and sufficient for both
of the original requirements of Setting 20.24. -/
theorem checkTable_success_iff (s : Finset J) :
    (∃ h, M.checkTable e ok T s = .inl h) ↔ M.Sufficient e ok s := by
  constructor
  · exact fun ⟨h, _⟩ => h
  · intro h
    cases M.checkTable e ok T s with
    | inl hs => exact ⟨hs, rfl⟩
    | inr b => exact (M.residual_invalid e ok b h).elim

end SHIGURE.LocalVisibility.Supplement.Menu
