import Formal.SHIGURE.Part6.OverwritePareto.Choice.Table

/-! # Testing every realized observation fiber

## Implementation notes

For the second class in Theorem 21.34 we use each table row as a
possible source of the observations. Testing a repeated fiber again
is harmless. If the search stops at a row, its observation carries
an obstruction. Otherwise the constructed function can select both
a representative and a common repair using those observations alone.
-/

namespace SHIGURE.Overwrite.Choice

open Query Query.Decision

universe u e v i w r
variable {U : Type u} {E : Type e} {V : E → Type v} {S : Type r}
variable {J : Type i} {A : J → Type w} [DecidableEq J] [∀ j, DecidableEq (A j)]
variable {law : ∀ k, U → V k → Prop} {q : ∀ j, U → A j}
variable {us : List U} {ks : List E} {js : List J}

/-- Theorem 21.34(2). Find an actual observation fiber having no common answer. -/
def obstruction (d : SystemSolver U V) (q : ∀ j, U → A j)
    (us : List U) (ks : List E) (js : List J) : Option U :=
  us.find? fun x => (respond d q us ks js (record q x js)).2.isNone

/-- Theorem 21.34(2). Build the requested procedure for every scope
and schedule. The negative case is decided before the decoder is run. -/
def solver (d : SystemSolver U V) (q : ∀ j, U → A j) (us : List U)
    (sets : S → List E) : Pareto.Solver A (fun _ : S => Output V) :=
  fun s js =>
    match obstruction d q us (sets s) js with
    | some _ => none
    | none => some (fun h => (respond d q us (sets s) js h).2)

/-- Rejection returns a particular input row whose fiber has no response. -/
theorem solver_none_iff (d : SystemSolver U V) (q : ∀ j, U → A j)
    (us : List U) (sets : S → List E) (s : S) (js : List J) :
    solver d q us sets s js = none ↔
      ∃ x, obstruction d q us (sets s) js = some x := by
  rw [solver]
  cases obstruction d q us (sets s) js <;> simp

variable [Preorder E] {s : E} {d : SystemSolver U V}

/-- Theorem 21.34(2). The returned row witnesses a fiber for which
each possible output fails on at least one row. -/
theorem obstruction_some (ok : SolvesSystems law d) (rows : ∀ x, x ∈ us) (allowed : ∀ k, k ∈ ks ↔ k ≤ s)
    {x : U} (e : obstruction d q us ks js = some x) :
    ∀ z, ∃ y, observe q (js.toFinset : Set J) x = observe q js.toFinset y ∧
      ¬ valid law s y z := by
  rw [obstruction] at e
  have bad := List.find?_some e
  have h := (respond_none_iff ok rows allowed).mp (Option.isNone_iff_eq_none.mp bad)
  intro z
  by_contra hn
  apply h
  refine ⟨z, fun y hy => ?_⟩
  by_contra hbad
  exact hn ⟨y, hy, hbad⟩

/-- Theorem 21.34(2). A successful scan recognizes exactly static sufficiency. -/
theorem obstruction_none_iff (ok : SolvesSystems law d) (rows : ∀ x, x ∈ us)
    (allowed : ∀ k, k ∈ ks ↔ k ≤ s) :
    obstruction d q us ks js = none ↔
      Selects (observe q (js.toFinset : Set J)) (valid law s) := by
  rw [obstruction, List.find?_eq_none, selects_iff_common]
  constructor
  · intro h x
    by_contra hf
    exact h x (rows x) (Option.isNone_iff_eq_none.mpr ((respond_none_iff ok rows allowed).mpr hf))
  · intro h x _ he
    exact (respond_none_iff ok rows allowed).mp (Option.isNone_iff_eq_none.mp he) (h x)

variable {scope : S → E} {sets : S → List E} {a : S}
variable {finish : History A → Option (Output V)}

/-- Theorem 21.34(2). A successful decoder computes an actual matching
representative and the same answer on every row of the observation fiber. -/
theorem solver_some (ok : SolvesSystems law d) (rows : ∀ x, x ∈ us) (allowed : ∀ k, k ∈ sets a ↔ k ≤ scope a)
    (e : solver d q us sets a js = some finish) (x : U) :
    ∃ y z, respond d q us (sets a) js (record q x js) = (some y, some z) ∧
      observe q (js.toFinset : Set J) x = observe q js.toFinset y ∧
      finish (record q x js) = some z ∧
      ∀ u, observe q (js.toFinset : Set J) x = observe q js.toFinset u →
        valid law (scope a) u z := by
  rw [solver] at e
  cases h : obstruction d q us (sets a) js with
  | some y => rw [h] at e; cases e
  | none =>
    rw [h] at e
    cases e
    obtain ⟨y, hy, eq⟩ := representative (q := q) d rows (sets a) js x
    cases out : (respond d q us (sets a) js (record q x js)).2 with
    | none =>
      have sel := (obstruction_none_iff ok rows allowed).mp h
      exact ((respond_none_iff ok rows allowed).mp out ((selects_iff_common _ _).mp sel x)).elim
    | some z =>
      exact ⟨y, z, Prod.ext hy out, eq, out, respond_some ok rows allowed out⟩

/-- Theorem 21.34(2). This finite fiber algorithm meets the complete
decision and construction contract of the Pareto search. -/
theorem solves (ok : SolvesSystems law d) (q : ∀ j, U → A j) (rows : ∀ x, x ∈ us)
    (allowed : ∀ a k, k ∈ sets a ↔ k ≤ scope a) :
    Pareto.Solves q (fun a => valid law (scope a)) (solver d q us sets) where
  none_iff a js := by
    rw [← obstruction_none_iff ok rows (allowed a), solver_none_iff]
    cases obstruction d q us (sets a) js <;> simp
  sound a js finish e x := by
    obtain ⟨_, z, _, _, out, hz⟩ := solver_some ok rows (allowed a) e x
    exact ⟨z, out, hz x rfl⟩

end SHIGURE.Overwrite.Choice
