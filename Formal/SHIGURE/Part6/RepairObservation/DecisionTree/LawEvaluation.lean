import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.LawAtoms

/-! # Filtering raw candidates by their actual primitive laws

Setting 21.19.

## Implementation notes

Positive formulas are evaluated recursively. An existential ranges over
one carrier table and the universal closure of a law ranges over a
product of the tables for its typed context. The empty context has a
single assignment even if some sorts have empty carriers. No order or
distinctness requirement on the tables is needed.
-/

namespace SHIGURE.Query.DecisionTree.PrimitiveTable

universe u
variable {σ : Signature.{u}} {M : Structure σ} (T : PrimitiveTable M)
  (complete : ∀ s (x : M.carrier s), x ∈ T.values s)

/-- The assignment table in the variable order of a law. -/
def assignments : (Γ : List σ.SortType) → List (Assignment M.carrier Γ)
  | [] => [Assignment.empty]
  | s :: Γ => (T.values s).flatMap fun x =>
      (assignments Γ).map fun e => Assignment.cons x e

include complete in
/-- The finite product covers all assignments, even for the empty context. -/
theorem mem_assignments {Γ : List σ.SortType} (e : Assignment M.carrier Γ) :
    e ∈ T.assignments Γ := by
  induction Γ with
  | nil =>
    rw [assignments, List.mem_singleton]
    exact Assignment.ext fun v => nomatch v
  | cons s Γ ih =>
    rw [assignments, List.mem_flatMap]
    exact ⟨e.head, complete s e.head, List.mem_map.mpr
      ⟨e.tail, ih e.tail, Assignment.cons_head_tail e⟩⟩

/-- Structural evaluation of positive syntax, scanning an existential
only on the finite table of the bound sort. -/
def formula : {Γ : List σ.SortType} → Formula σ Γ → Assignment M.carrier Γ → Bool
  | _, .atom a, e => T.atom a e
  | _, .truth, _ => true
  | _, .falsehood, _ => false
  | _, .conj p q, e => formula p e && formula q e
  | _, .disj p q, e => formula p e || formula q e
  | _, @Formula.ex _ _ s p, e =>
    (T.values s).any fun x => formula p (Assignment.cons x e)

include complete in
/-- Recursive evaluation agrees with satisfaction on every assignment. -/
theorem formula_iff {Γ : List σ.SortType} (p : Formula σ Γ)
    (e : Assignment M.carrier Γ) : T.formula p e = true ↔ p.Holds M e := by
  induction p with
  | atom a => exact T.atom_iff a e
  | truth => exact iff_of_true rfl trivial
  | falsehood => simp only [formula, Formula.holds_falsehood_iff, Bool.false_eq_true]
  | conj p q hp hq =>
    rw [formula, Bool.and_eq_true, hp, hq, Formula.holds_conj]
  | disj p q hp hq =>
    rw [formula, Bool.or_eq_true, hp, hq, Formula.holds_disj]
  | ex p ih =>
    rw [formula, List.any_eq_true, Formula.holds_ex]
    exact exists_congr fun x => (and_iff_right (complete _ x)).trans (ih _)

/-- Check the implication of a single law on every applicable row. -/
def law (l : Law σ) : Bool :=
  (T.assignments l.context).all fun e =>
    !(T.formula l.input e) || T.formula l.conclusion e

include complete in
/-- The finite law check is equivalent to the original quantified law. -/
theorem law_iff (l : Law σ) : T.law l = true ↔ l.Holds M := by
  rw [law, List.all_eq_true, l.holds_iff]
  refine forall_congr' fun e => ?_
  rw [imp_iff_right (T.mem_assignments complete e), ← T.formula_iff complete,
    ← T.formula_iff complete]
  cases T.formula l.input e <;> simp

end SHIGURE.Query.DecisionTree.PrimitiveTable
