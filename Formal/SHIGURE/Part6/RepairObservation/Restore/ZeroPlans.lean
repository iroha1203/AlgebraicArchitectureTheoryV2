import Formal.SHIGURE.Part6.RepairObservation.Plans.Zero
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionSolver

/-! # The initial joint solve in original coordinates

## Implementation notes

Proposition 21.9. First solve the known equations. If that succeeds,
search the affine family for one input and correction satisfying the
joint system. Neither search uses a query. The same two eliminations
occur in both program constructors. Failure in either search produces
the two constant programs, including when the known fiber is empty.
-/

namespace SHIGURE.Correction
open Matrix Smith Query Query.Decision Query.Enumeration Effective

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)
  [DecidableEq k]

local notation "family" => Effective.known (coordinateMatrix b c E.D)
  (coordinateMatrix a c E.B) (c E.b) (coordinateMatrix a i L) (i s)

/-- Return a known input together with a correction, both decoded. -/
def findSolvableInCoordinates : Option (X × H) :=
  ((family).bind (fun P => P.anchor (fieldStrategy k))).map (Prod.map a.symm b.symm)

/-- The first test distinguishes the empty known fiber. -/
theorem known_coordinates_none_iff : family = none ↔ ¬ ∃ x, L x = s := by
  rw [known_none_iff, a.surjective.exists]
  exact not_congr (exists_congr fun x => by rw [coordinateMatrix_encode, i.injective.eq_iff])

/-- A successful second solve returns a correction for its actual input. -/
theorem findSolvableInCoordinates_some {x h}
    (e : E.findSolvableInCoordinates a b c i L s = some (x, h)) :
    L x = s ∧ E.D h = E.rhs x := by
  obtain ⟨⟨v, z⟩, found, eq⟩ := Option.map_eq_some_iff.mp e
  cases eq
  obtain ⟨P, f, anchor⟩ := Option.bind_eq_some_iff.mp found
  have hv := (P.anchor_some _ anchor).1
  have hz := (P.anchor_some _ anchor).2
  rw [(known_some _ _ _ _ _ f).2.2.2.2] at hv
  rw [known_equation _ _ _ _ _ f] at hz
  refine ⟨i.injective ?_, (E.equation_inCoordinates_iff a b c _ z).mp ?_⟩
  · rw [← coordinateMatrix_mulVec]
    exact hv
  · rw [a.apply_symm_apply]
    exact hz

/-- Failure in either test means exactly that no known input has a
correction. This uses the whole known fiber, including the empty case. -/
theorem findSolvableInCoordinates_none_iff :
    E.findSolvableInCoordinates a b c i L s = none ↔
      ∀ x : {x // L x = s}, ¬ E.Solvable x.val := by
  constructor
  · intro failed x hx
    rw [findSolvableInCoordinates, Option.map_eq_none_iff] at failed
    cases f : family with
    | none => exact (E.known_coordinates_none_iff a b c i L s).mp f ⟨_, x.property⟩
    | some P =>
      rw [f, Option.bind_some, P.anchor_none_iff,
        (known_some _ _ _ _ _ f).2.2.2.2, known_equation _ _ _ _ _ f] at failed
      exact failed ⟨a x.val, (coordinateInputs a i L s x).property,
        (E.solvable_inCoordinates_iff a b c x.val).mpr hx⟩
  · intro h
    cases ok : E.findSolvableInCoordinates a b c i L s with
    | none => rfl
    | some z =>
      obtain ⟨hx, hz⟩ := E.findSolvableInCoordinates_some a b c i L s ok
      exact (h ⟨z.1, hx⟩ ⟨z.2, hz⟩).elim

variable [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)

/-- On both failure branches the generated programs return the
prescribed negative answers without a single query. -/
theorem findSolvableInCoordinates_zero
    (h : E.findSolvableInCoordinates a b c i L s = none) :
    E.solveDecisionInCoordinates a b c i L s query cols all =
      .inr ([], plan [] (fun _ => some false)) ∧
    E.solveInCoordinates a b c i L s query cols all =
      .inr ([], plan [] (fun _ => some none)) := by
  rw [E.solveDecisionInCoordinates_inr_iff]
  letI := LocalVisibility.Affine.tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  rw [findSolvableInCoordinates, Option.map_eq_none_iff] at h
  cases f : family with
  | none =>
    have both := empty_plans (coordinateMatrix b c E.D) (coordinateMatrix a c E.B) (c E.b)
      (coordinateMatrix a i L) (i s) (coordinateRows a query) cols
      ((known_none_iff _ _ _ _ _).mp f)
    exact ⟨(outcome_positive _ _ _ _).mpr both.1, (outcome_positive _ _ _ _).mpr both.2⟩
  | some P =>
    rw [f, Option.bind_some] at h
    have both := (insoluble_plans _ _ _ _ _ (coordinateRows a query) cols f h).2
    exact ⟨(outcome_positive _ _ _ _).mpr both.1, (outcome_positive _ _ _ _).mpr both.2⟩

end SHIGURE.Correction
