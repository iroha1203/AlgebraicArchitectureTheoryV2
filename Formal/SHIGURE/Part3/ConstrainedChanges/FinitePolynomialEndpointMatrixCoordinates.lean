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

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
