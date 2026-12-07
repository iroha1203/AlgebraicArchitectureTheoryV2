import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointEvaluation

/-! # Intrinsic finite matrix coordinates and their retained basis vectors

## Implementation notes

Prescribed output coordinates live in the sort-indexed union of typed state
vectors. Reading a different summand gives zero, while reading the
prescribed summand gives the specified vector component.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

/-- Use the specified standard basis vector at its original sort. -/
def endpointProbeBasis {σ : Type u} {m : σ → ℕ} (K : Type u) [CommRing K]
    (e : Σ s, Fin (m s)) : Σ s, Fin (m s) → K :=
  ⟨e.1, Pi.single e.2 1⟩

/-- Read the specified coordinate if the actual output has that sort. -/
def endpointProbeCoordinate {σ : Type u} {m : σ → ℕ} (K : Type u) [CommRing K]
    (i : Σ s, Fin (m s)) (x : Σ s, Fin (m s) → K) : K := by
  classical
  exact if h : x.1 = i.1 then x.2 (cast (congrArg (fun s => Fin (m s)) h.symm) i.2) else 0

variable {σ τ : Type u} {m : σ → ℕ} {n : τ → ℕ}
  (keep : τ → σ) (rank : ∀ t, n t = m (keep t))

/-- Forget the retained declaration witness on an individual matrix
coordinate, keeping the prescribed finite index. -/
def endpointProbeCoordinateForget :
    (Σ t, Fin (n t)) → Σ s, Fin (m s)
  | ⟨t, i⟩ => ⟨keep t, Fin.cast (rank t) i⟩

/-- Forget the retained declaration witness on a whole labelled vector. -/
def endpointProbeVectorForget (K : Type u) :
    (Σ t, Fin (n t) → K) → Σ s, Fin (m s) → K
  | ⟨t, x⟩ => ⟨keep t, cast (congrArg (fun r => Fin r → K) (rank t)) x⟩

variable (K : Type u) [CommRing K]

/-- The prescribed rank transport takes the same standard basis vector
to the standard basis vector at the transported coordinate. -/
private theorem endpointProbeBasis_cast {a b : ℕ} (h : a = b) (i : Fin a) :
    cast (congrArg (fun r => Fin r → K) h) (Pi.single i (1 : K)) =
      Pi.single (Fin.cast h i) 1 := by
  cases h
  rfl

/-- The basis of a retained coordinate is the original basis of that same
coordinate after forgetting the declaration witness. -/
theorem endpointProbeBasis_forget (p : Σ t, Fin (n t)) :
    endpointProbeVectorForget keep rank K (endpointProbeBasis K p) =
      endpointProbeBasis K (endpointProbeCoordinateForget keep rank p) := by
  rcases p with ⟨t, i⟩
  apply congrArg (fun x : Fin (m (keep t)) → K => (⟨keep t, x⟩ : Σ s, Fin (m s) → K))
  exact endpointProbeBasis_cast K (rank t) i

omit [CommRing K] in
/-- Applying the transported vector at the corresponding transported
coordinate is evaluation at the same original input. -/
private theorem endpointProbeCoordinate_cast {a b : ℕ} (h : a = b)
    (x : Fin a → K) (i : Fin a) :
    (cast (congrArg (fun r => Fin r → K) h) x) (Fin.cast h i) = x i := by
  cases h
  rfl

/-- Reading a retained coordinate before or after forgetting support has
the same value. Injectivity of retained sorts ensures that a different
sort stays different in the original diagram. -/
theorem endpointProbeCoordinate_forget (injective : Function.Injective keep)
    (p : Σ t, Fin (n t)) (x : Σ t, Fin (n t) → K) :
    endpointProbeCoordinate K (endpointProbeCoordinateForget keep rank p)
        (endpointProbeVectorForget keep rank K x) =
      endpointProbeCoordinate K p x := by
  classical
  rcases p with ⟨t, i⟩
  rcases x with ⟨s, x⟩
  by_cases same : s = t
  · subst s
    simpa only [endpointProbeCoordinate, endpointProbeCoordinateForget, endpointProbeVectorForget,
      dif_pos rfl, cast_eq] using endpointProbeCoordinate_cast K (rank t) x i
  · have different : keep s ≠ keep t := fun h => same (injective h)
    simp only [endpointProbeCoordinate, endpointProbeCoordinateForget, endpointProbeVectorForget,
      dif_neg same, dif_neg different]

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
