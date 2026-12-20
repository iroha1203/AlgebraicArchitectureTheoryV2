import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Execution

/-! # Asking a fixed list through a history rule

## Implementation notes

For the upper bounds of Theorems 20.7 and 21.6 a fixed order suffices.
The schedule is an actual list so a finite table algorithm can supply it
without making a noncomputable choice of an order on a finite set. The
decoder receives only the history. The input is used solely in the proofs
describing which histories occur.
-/

namespace SHIGURE.Query.Decision

universe u v w z
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}

/-- §20.4. The history produced by reading a fixed list, most recent answer first. -/
def record (q : ∀ j : J, U → A j) (x : U) (js : List J) : History A :=
  (js.map fun j => (⟨j, q j x⟩ : Sigma A)).reverse

/-- API for building up recorded answers along a nonempty schedule. -/
theorem record_cons (q : ∀ j : J, U → A j) (x : U) (j : J) (js : List J) :
    record q x (j :: js) = record q x js ++ [⟨j, q j x⟩] := by
  simp only [record, List.map_cons, List.reverse_cons]

/-- API for matching an input against a finite table of replies. -/
theorem record_eq_iff {q : ∀ j : J, U → A j} {x y : U} {js : List J} :
    record q x js = record q y js ↔ ∀ j ∈ js, q j x = q j y := by
  simp only [record, List.reverse_inj, List.map_inj_left]
  exact ⟨fun h j hj => eq_of_heq (Sigma.mk.inj (h j hj)).2,
    fun h j hj => congrArg (Sigma.mk j) (h j hj)⟩

/-- §20.4. Ask the next scheduled query or invoke the final decoder. -/
def plan (js : List J) (finish : History A → Option Z) : Rule A Z := fun h =>
  match js.drop h.length with
  | [] => (finish h).map Sum.inr
  | j :: _ => some (.inl j)

variable {q : ∀ j : J, U → A j} {finish : History A → Option Z}
variable {x : U} {js ks : List J} {z : Z}

/-- API for starting the fixed rule in the middle of its schedule. -/
theorem runs_plan_of_drop {h : History A} (e : js.drop h.length = ks)
    (out : finish (record q x ks ++ h) = some z) :
    Runs q (plan js finish) x h ks z := by
  induction ks generalizing h with
  | nil =>
    apply Runs.stop
    change finish h = some z at out
    simp only [plan, e, out, Option.map_some]
  | cons j ks ih =>
    refine .ask (by simp only [plan, e]) (ih ?_ ?_)
    · rw [List.length_cons, ← List.drop_drop, e]
      rfl
    · rw [record_cons, List.append_assoc] at out
      exact out

/-- §20.4. The history rule really executes the prescribed list, including
repetitions, and stops with the decoder's answer. -/
theorem runs_plan (out : finish (record q x js) = some z) :
    Runs q (plan js finish) x [] js z :=
  runs_plan_of_drop (List.drop_zero (l := js)) (by rwa [List.append_nil])

/-- API for finite implementations. A budget equal to the length of the
schedule suffices to compute the decoded value through the answer oracle. -/
theorem execute_plan (out : finish (record q x js) = some z) :
    execute (plan js finish) (fun j => q j x) [] js.length = some z :=
  (runs_plan out).execute_eq (Nat.le_refl _)

/-- API turning a decoder valid for realizable histories into a correct rule. -/
theorem correct_plan {valid : U → Z → Prop}
    (ok : ∀ x, ∃ z, finish (record q x js) = some z ∧ valid x z) :
    Correct q valid (plan js finish) := by
  intro x
  obtain ⟨z, out, hz⟩ := ok x
  exact ⟨js, z, runs_plan out, hz⟩

end SHIGURE.Query.Decision
