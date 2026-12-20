import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Computation
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Elimination

/-! # Public completion with unordered finite labels

Proposition 20.26 from three finite lists, without any prescribed sorting.

## Implementation notes

The three tables may list a label repeatedly. We use the order of first
occurrence both to build the matrices and to interpret their rows in a
returned counterexample. A successful result refers to subsets of the
original reading labels. The arithmetic is supplied by the same integer
or field reduction as in `completeMatrices`.
-/

namespace SHIGURE.LocalVisibility.Affine.Menu

open scoped NNRat
universe r i d j
variable {I : Type i} [DecidableEq I] {E : Type d} [DecidableEq E] {J : Type j} [DecidableEq J]
variable (is : List I) (ds : List E) (js : List J)
  (hi : ∀ i, i ∈ is) (hd : ∀ d, d ∈ ds) (hj : ∀ j, j ∈ js)
variable {R : Type r} [CommRing R] {D : Data R I E} (M : Menu D J) (c : J → ℚ≥0)

/-- The output of the finite procedure, interpreted in the given label tables. -/
abbrev TableOutput :=
  letI := Fintype.ofList is hi
  letI := Fintype.ofList ds hd
  letI := Fintype.ofList js hj
  letI := tableOrder is hi
  letI := tableOrder ds hd
  letI := tableOrder js hj
  M.Output c

variable [IsDomain R] [DecidableEq R] (s : Smith.Strategy R)

/-- Generate the orders, test the selections, and return both optima
or a pair or family still failing at the full selection. -/
def completeFromLists : TableOutput is ds js hi hd hj M c :=
  letI := Fintype.ofList is hi
  letI := Fintype.ofList ds hd
  letI := Fintype.ofList js hj
  letI := tableOrder is hi
  letI := tableOrder ds hd
  letI := tableOrder js hj
  M.completeMatrices s c

/-- The failure branch is exact even for empty lists of readings,
patches, or overlaps. -/
theorem completeFromLists_failure_iff :
    (∃ b, completeFromLists is ds js hi hd hj M c s = .inr b) ↔
      (letI := Fintype.ofList ds hd
       letI := Fintype.ofList js hj
       letI := tableOrder is hi
       letI := tableOrder ds hd
       letI := tableOrder js hj
       letI : DecidableEq I := LinearOrder.toDecidableEq
       ¬ ∃ t, M.Good t) := by
  letI := Fintype.ofList is hi
  letI := Fintype.ofList ds hd
  letI := Fintype.ofList js hj
  letI := tableOrder is hi
  letI := tableOrder ds hd
  letI := tableOrder js hj
  exact M.completeMatrices_failure_iff s c

end SHIGURE.LocalVisibility.Affine.Menu
