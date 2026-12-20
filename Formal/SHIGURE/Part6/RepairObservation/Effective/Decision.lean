import Formal.SHIGURE.Part6.RepairObservation.Effective.Test

/-! # Effective tests for decision and numerical correction

Equations (21.5) and (21.15) in Proposition 21.9 and Theorem 21.25.

## Implementation notes

The first scan checks membership of the observed direction's image
in the range of D by the same reduction used for the anchor. The
second checks whether that image under B is itself zero. Neither scan
assumes that a solvable anchor has already been found.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith
universe r j
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n) (S : Finset J)

/-- Return a hidden vector whose image is outside the correction image. -/
def decisionFailure : Option (Fin n → R) :=
  P.failure σ O S ((LinearMap.range P.E.D).comap P.E.B)
    (fun u => (σ.reduce P.D).decideImage (P.B *ᵥ u))

/-- The decision test passes exactly when every hidden image can be canceled. -/
theorem decisionFailure_none_iff :
    P.decisionFailure σ O S = none ↔
      ∀ u, P.Hidden O S u → P.E.B u ∈ LinearMap.range P.E.D :=
  P.failure_none_iff σ O S ((LinearMap.range P.E.D).comap P.E.B)
    (fun u => (σ.reduce P.D).decideImage (P.B *ᵥ u))

/-- The returned direction has nonzero obstruction. -/
theorem decisionFailure_some {u} (h : P.decisionFailure σ O S = some u) :
    P.Hidden O S u ∧ P.E.B u ∉ LinearMap.range P.E.D :=
  P.failure_some σ O S ((LinearMap.range P.E.D).comap P.E.B)
    (fun x => (σ.reduce P.D).decideImage (P.B *ᵥ x)) h

/-- Return a hidden vector whose right hand side variation is nonzero. -/
def numericalFailure : Option (Fin n → R) :=
  P.failure σ O S (LinearMap.ker P.E.B)
    (fun u => inferInstanceAs (Decidable (P.B *ᵥ u = 0)))

/-- The numerical test passes exactly when all hidden images vanish. -/
theorem numericalFailure_none_iff :
    P.numericalFailure σ O S = none ↔ ∀ u, P.Hidden O S u → P.E.B u = 0 :=
  P.failure_none_iff σ O S (LinearMap.ker P.E.B)
    (fun u => inferInstanceAs (Decidable (P.B *ᵥ u = 0)))

/-- The returned direction really changes the right hand side. -/
theorem numericalFailure_some {u} (h : P.numericalFailure σ O S = some u) :
    P.Hidden O S u ∧ P.E.B u ≠ 0 :=
  P.failure_some σ O S (LinearMap.ker P.E.B)
    (fun x => inferInstanceAs (Decidable (P.B *ᵥ x = 0))) h

end SHIGURE.Correction.Effective.Data
