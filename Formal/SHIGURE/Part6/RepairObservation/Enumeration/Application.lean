import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Matrix
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Success

/-! # Direct field-table algorithm for finite linear repair

## Implementation notes

Proposition 21.9(5) applies the general enumeration theorem to the
coordinate equation of Section 21.3. The output predicates here are
exactly the ones used with Theorems 21.4 and 21.6. Failure provides
two indistinguishable input vectors. Testing the first input once more
orients this pair to produce a soluble base point and a hidden direction
violating the appropriate kernel inclusion.
-/

namespace SHIGURE.Query.Enumeration.Coordinates

open Decision

variable {K J : Type*} [Field K] [DecidableEq K] [DecidableEq J] {n d m l : ℕ}
  (M : Coordinates K J n d m l) {field : List K} {cols : List J}
  (scalars : ∀ a, a ∈ field) (columns : ∀ j, j ∈ cols)

/-- Proposition 21.9(5). The decision plan is statically optimal with
the advertised worst count, or its two inputs preclude every rule. -/
theorem decision_certified :
    Certified M.oracle (fun v => M.system.Decision v.val) (M.decision scalars columns) :=
  decisionPlan_certified M.system Subtype.val M.oracle columns (M.mem_inputs scalars)
    (mem_vectors scalars d)

/-- Proposition 21.9(5). The numerical plan has the corresponding
specification for the full relation of valid corrections (21.4). -/
theorem numerical_certified :
    Certified M.oracle (fun v => M.system.Valid v.val) (M.numerical scalars columns) :=
  numericalPlan_certified M.system Subtype.val M.oracle columns (M.mem_inputs scalars)
    (mem_vectors scalars d)

/-- The empty and entirely insoluble fibers each return two explicit
zero-query procedures before enumerating subsets. -/
theorem zero (bad : ∀ v : M.family, ¬ M.system.Solvable v.val) :
    M.decision scalars columns = .inr ([], stop false) ∧
      M.numerical scalars columns = .inr ([], stop none) :=
  plans_zero M.system Subtype.val M.oracle columns (M.mem_inputs scalars)
    (mem_vectors scalars d) bad

/-- Proposition 21.9(5). Compute a base point and a displacement from
the returned pair, ordering the inputs by the test on the first row. -/
def witness (field : List K) (x y : M.family) : M.family × (Fin n → K) :=
  if (correction M.system (vectors field d) x.val).isSome then (x, y.val - x.val)
  else (y, x.val - y.val)

omit [DecidableEq J] [DecidableEq K] in
/-- Indistinguishable inputs differ by a vector in the two relevant kernels. -/
theorem hidden (x y : M.family) (agree : ∀ j, M.oracle j x = M.oracle j y) :
    y.val - x.val ∈ M.L.mulVecLin.ker ∧ ∀ j, M.questions j (y.val - x.val) = 0 := by
  refine ⟨(Correction.known M.L.mulVecLin M.s x y.val).mp y.property, fun j => ?_⟩
  rw [map_sub, sub_eq_zero]
  exact (agree j).symm

include scalars in
omit [DecidableEq J] in
/-- A violation in either orientation produces a violation with the
base point soluble. -/
theorem witness_spec {W : Type*} [AddCommGroup W] [Module K W] (C : (Fin n → K) →ₗ[K] W)
    {x y : M.family} (agree : ∀ j, M.oracle j x = M.oracle j y)
    (pos : M.system.Solvable x.val ∨ M.system.Solvable y.val)
    (bad : C (x.val - y.val) ≠ 0) :
    let p := M.witness field x y
    M.system.Solvable p.1.val ∧ p.2 ∈ M.L.mulVecLin.ker ∧
      (∀ j, M.questions j p.2 = 0) ∧ C p.2 ≠ 0 := by
  have test := correction_isSome M.system (mem_vectors scalars d) x.val
  unfold witness
  split
  · rename_i h
    obtain ⟨ker, eq⟩ := M.hidden x y agree
    refine ⟨test.mp h, ker, eq, ?_⟩
    change C (y.val - x.val) ≠ 0
    rw [← neg_sub, map_neg, neg_ne_zero]
    exact bad
  · rename_i h
    obtain ⟨ker, eq⟩ := M.hidden y x (fun j => (agree j).symm)
    exact ⟨pos.resolve_left (mt test.mpr h), ker, eq, bad⟩
/-- Proposition 21.9(5). Failure of decision produces a soluble base
point and a hidden direction with nonzero class in the cokernel. -/
theorem decision_witness {x y : M.family} (e : M.decision scalars columns = .inl (x, y)) :
    let p := M.witness field x y
    M.system.Solvable p.1.val ∧ p.2 ∈ M.L.mulVecLin.ker ∧
      (∀ j, M.questions j p.2 = 0) ∧ M.system.direction p.2 ≠ 0 := by
  have cert := M.decision_certified scalars columns
  obtain ⟨agree, bad, _⟩ := cert.negative e
  apply M.witness_spec scalars M.system.direction agree
  · by_cases hx : M.system.Solvable x.val
    · exact Or.inl hx
    · exact Or.inr (not_not.mp fun hy => bad ⟨false, (M.system.decide_false _).mpr hx,
        (M.system.decide_false _).mpr hy⟩)
  · intro h
    rw [← M.system.obstruction_sub, sub_eq_zero] at h
    have same : M.system.Solvable x.val ↔ M.system.Solvable y.val := by
      rw [M.system.solvable_iff, M.system.solvable_iff, h]
    obtain ⟨z, hz⟩ := M.system.exists_valid x.val
    have yes := M.system.decision_of_valid hz
    exact bad ⟨z.isSome, yes, yes.trans same⟩

/-- Proposition 21.9(5). Failure of numerical repair produces a soluble
base point and a hidden direction with nonzero change in the right hand side. -/
theorem numerical_witness {x y : M.family} (e : M.numerical scalars columns = .inl (x, y)) :
    let p := M.witness field x y
    M.system.Solvable p.1.val ∧ p.2 ∈ M.L.mulVecLin.ker ∧
      (∀ j, M.questions j p.2 = 0) ∧ M.system.B p.2 ≠ 0 := by
  have cert := M.numerical_certified scalars columns
  obtain ⟨agree, bad, _⟩ := cert.negative e
  apply M.witness_spec scalars M.system.B agree
  · by_cases hx : M.system.Solvable x.val
    · exact Or.inl hx
    · exact Or.inr (not_not.mp fun hy => bad ⟨none, hx, hy⟩)
  · intro h
    rw [← M.system.rhs_sub, sub_eq_zero] at h
    obtain ⟨z, hz⟩ := M.system.exists_valid x.val
    exact bad ⟨z, hz, (M.system.valid_congr h z).mp hz⟩

end SHIGURE.Query.Enumeration.Coordinates
