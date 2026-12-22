import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelChartEquations

/-! # Changes of pivot on the overlaps of Hankel charts (Theorem 23.10)

## Implementation notes

The image sheaf is defined on the whole scheme. Each minor gives coordinates on
its own open. On an affine open in the intersection, read the rows of the new
pivot on the inclusion associated to the old one. The two splitting identities
give the cocycle and intertwine the induced operation matrices. Thus even
over a nonreduced base we can compare actual entries on overlaps without
any chosen global trivialization or pointwise test on fields.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open SHIGURE.RepairCharts

noncomputable section

variable {R : Type*} [CommRing R] {I J I' J' : Type*} {r r' : ℕ}
  {A : Matrix I J R} {B : Matrix I' J' R}
  {p q : Pivot I J r} {p' q' : Pivot I' J' r'}
  [Fintype I] [DecidableEq I]

/-- The matrix from the image basis at the first pivot to that at the second. -/
def transition (p q : Pivot I J r) (A : Matrix I J R) : Matrix (Fin r) (Fin r) R :=
  retraction q * inclusion p A

/-- Reading a column in either basis yields the same vector after the transition. -/
theorem transition_projection (hp : p.Valid A) (hq : q.Valid A) :
    transition p q A * projection p A = projection q A := by
  rw [transition, Matrix.mul_assoc, inclusion_projection hp, retraction_mul hq]

/-- Reading back using the same pivot fixes every coordinate, including at rank zero. -/
theorem transition_self (h : p.Valid A) : transition p p A = 1 :=
  retraction_inclusion h

variable [Fintype J] [DecidableEq J]

/-- Either chart gives exactly the same vector in the ambient output module. -/
theorem inclusion_transition (hp : p.Valid A) (hq : q.Valid A) :
    inclusion q A * transition p q A = inclusion p A := by
  calc
    _ = inclusion q A * transition p q A * projection p A * rightInverse p A := by
      rw [Matrix.mul_assoc, projection_rightInverse hp, Matrix.mul_one]
    _ = inclusion p A := by
      rw [Matrix.mul_assoc (inclusion q A), transition_projection hp hq,
        inclusion_projection hq, mul_rightInverse hp]

/-- The intermediate choice cancels on triple overlaps. The last row selection
may be arbitrary because it is applied to the same ambient vector. -/
theorem transition_comp (hp : p.Valid A) (hq : q.Valid A) (t : Pivot I J r) :
    transition q t A * transition p q A = transition p t A := by
  change retraction t * inclusion q A * transition p q A = retraction t * inclusion p A
  rw [Matrix.mul_assoc, inclusion_transition hp hq]

/-- The opposite transition is a two-sided inverse. -/
theorem transition_inverse (hp : p.Valid A) (hq : q.Valid A) :
    transition q p A * transition p q A = 1 ∧ transition p q A * transition q p A = 1 :=
  ⟨(transition_comp hp hq p).trans (transition_self hp),
    (transition_comp hq hp q).trans (transition_self hq)⟩

/-- The transition is the matrix of the identity on the common image. -/
theorem transition_eq_operation (hp : p.Valid A) (hq : q.Valid A) :
    transition p q A = operation p q A A := by
  apply (operation_unique hp hq _ _ _).symm
  rw [inclusion_transition hp hq, inclusion_projection hp]

/-- The overlap comparison itself commutes with any change of the coefficient ring. -/
theorem transition_map (hp : p.Valid A) (hq : q.Valid A)
    {T : Type*} [CommRing T] (φ : R →+* T) :
    (transition p q A).map φ = transition p q (A.map φ) := by
  rw [transition_eq_operation hp hq, operation_map hp,
    transition_eq_operation (hp.map φ) (hq.map φ)]

variable [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']

/-- Condition 2 makes the induced operation compatible with independent
changes of basis at its source and target. -/
theorem transition_operation (hp : p.Valid A) (hq : q.Valid A)
    (hp' : p'.Valid B) (hq' : q'.Valid B) (G : Matrix I' J R)
    (hk : LinearMap.ker A.mulVecLin ≤ LinearMap.ker G.mulVecLin)
    (hi : LinearMap.range G.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    transition p' q' B * operation p p' A G =
      operation q q' A G * transition p q A := by
  let X := transition p' q' B * operation p p' A G
  let Y := operation q q' A G * transition p q A
  have h : inclusion q' B * X * projection p A = inclusion q' B * Y * projection p A := by
    dsimp only [X, Y]
    rw [← Matrix.mul_assoc, inclusion_transition hp' hq', operation_equation hp hp' G hk hi,
      ← Matrix.mul_assoc (inclusion q' B), Matrix.mul_assoc _ (transition p q A),
      transition_projection hp hq, operation_equation hq hq' G hk hi]
  have h' := congrArg (fun Z => retraction q' * Z * rightInverse p A) h
  dsimp only at h'
  simpa only [← Matrix.mul_assoc, retraction_inclusion hq', Matrix.one_mul,
    Matrix.mul_assoc X, Matrix.mul_assoc Y, projection_rightInverse hp, Matrix.mul_one] using h'

end

end SHIGURE.MinimalScheme.HankelChart
