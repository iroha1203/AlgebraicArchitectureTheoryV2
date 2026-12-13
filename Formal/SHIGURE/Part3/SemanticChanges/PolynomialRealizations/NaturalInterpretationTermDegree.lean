import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermPolynomialSubstitution
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MvPolynomialCompositionDegree

/-! # Structural degree bounds for actual typed translation terms

Proposition 7.9(4) restricts a bounded polynomial family along terms whose
degrees fit the source bounds. The estimates below compute a sufficient bound
from the target's primitive degrees on the original Part I `Term` syntax.

## Implementation notes

The argument maximum is a recursion on the finite ordered input list. It is
zero for no arguments and does not require a finite sort vocabulary. A strict
binding substitutes its initializer for the head and degree-one variables for
the tail, giving `bodyWeight * max 1 initWeight`. These are upper bounds:
cancellation can make the exact generic polynomial have smaller degree.
The polynomial side is the previously extracted `termPolynomial`, connected
to the original all-algebra evaluator by `termPolynomial_substitute` and
`termPolynomial_letBind`.
-/

universe u

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

/-- Maximum weight over the actual ordered input positions, with empty maximum zero. -/
def termArgumentMaximum {S : Type u} : (Γ : List S) → (∀ {s}, Var Γ s → ℕ) → ℕ
  | [], _ => 0
  | _ :: Γ, weight => max (weight .here) (termArgumentMaximum Γ (fun i => weight (.there i)))

/-- Every typed input position is bounded by the maximum over its original argument list. -/
theorem le_termArgumentMaximum {S : Type u} {Γ : List S}
    (weight : ∀ {s}, Var Γ s → ℕ) {s : S} (i : Var Γ s) :
    weight i ≤ termArgumentMaximum Γ weight := by
  induction i with
  | here => exact Nat.le_max_left _ _
  | there i ih => exact (ih (fun j => weight (.there j))).trans (Nat.le_max_right _ _)

namespace PrimitiveDegreeBounds

variable {sig : Signature.{u}} [IsEmpty sig.Partial]

/-- Structural degree weight for Proposition 7.9(4), using the target primitive
bounds and the original typed term constructors, including strict binding. -/
def termWeight (d : PrimitiveDegreeBounds sig) :
    {Γ : List sig.SortType} → {s : sig.SortType} → Term sig Γ s → ℕ
  | _, _, .var _ => 1
  | _, _, .app (.total f) args =>
    d.total f * termArgumentMaximum _ (fun i => d.termWeight (args i))
  | _, _, .app (.quantity q) args =>
    d.quantity q * termArgumentMaximum _ (fun i => d.termWeight (args i))
  | _, _, .app (.partialOp p) _ => isEmptyElim p
  | _, _, .letBind init body => d.termWeight body * max 1 (d.termWeight init)

/-- Proposition 7.9(4) degree base case. Assign unit weight to a variable because its universal
input is a coordinate, independently of primitive bounds. -/
@[simp] theorem termWeight_var (d : PrimitiveDegreeBounds sig)
    {Γ : List sig.SortType} {s} (i : Var Γ s) : d.termWeight (.var i) = 1 := rfl

/-- Total application multiplies its primitive bound by the maximum argument weight. -/
theorem termWeight_total (d : PrimitiveDegreeBounds sig) {Γ : List sig.SortType}
    (f : sig.Total) (args : ∀ {t}, Var (sig.totalArity f).inputs t → Term sig Γ t) :
    d.termWeight (.app (.total f) args) =
      d.total f * termArgumentMaximum _ (fun i => d.termWeight (args i)) := rfl

/-- Quantities use their own separate primitive bound and the same ordered argument maximum. -/
theorem termWeight_quantity (d : PrimitiveDegreeBounds sig) {Γ : List sig.SortType}
    (q : sig.Quantity) (args : ∀ {t}, Var (sig.quantityArity q).inputs t → Term sig Γ t) :
    d.termWeight (.app (.quantity q) args) =
      d.quantity q * termArgumentMaximum _ (fun i => d.termWeight (args i)) := rfl

/-- Strict binding accounts for its initializer and for every degree-one old variable. -/
theorem termWeight_letBind (d : PrimitiveDegreeBounds sig)
    {Γ : List sig.SortType} {s t} (init : Term sig Γ s) (body : Term sig (s :: Γ) t) :
    d.termWeight (.letBind init body) = d.termWeight body * max 1 (d.termWeight init) := rfl

end PrimitiveDegreeBounds

noncomputable section

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}

/-- The generic coordinate has degree at most one even over the zero coefficient ring. -/
private theorem coordinate_totalDegree_le_one {I : Type u} (i : I) :
    (X i : MvPolynomial I R).totalDegree ≤ 1 := by
  simpa using totalDegree_monomial_le (Finsupp.single i 1) (1 : R)

/-- Proposition 7.9(4), sufficient structural estimate: every coordinate of the
actual generic term polynomial is bounded uniformly by the target primitive
degree data. No additional Law or semantic closure certificate is an input. -/
theorem NaturalStructure.termPolynomial_totalDegree_le
    (A : NaturalStructure R sig rank) (d : PrimitiveDegreeBounds sig)
    (hA : A.HasDegreeBounds d) {Γ : List sig.SortType} {s : sig.SortType}
    (t : Term sig Γ s) (j : Fin (rank s)) :
    (A.termPolynomial t j).totalDegree ≤ d.termWeight t := by
  induction t with
  | var i =>
    rw [A.termPolynomial_var, PrimitiveDegreeBounds.termWeight_var]
    exact coordinate_totalDegree_le_one _
  | app op args ih =>
    cases op with
    | total f =>
      rw [A.termPolynomial_total, PrimitiveDegreeBounds.termWeight_total]
      apply totalDegree_bind_one_le_of_forall
      · exact (mem_restrictTotalDegree _ (d.total f) (A.coefficients.total f j)).1 (hA.1 f j)
      · intro p
        exact (ih p.1.2 p.2).trans
          (le_termArgumentMaximum (fun i => d.termWeight (args i)) p.1.2)
    | quantity q =>
      rw [A.termPolynomial_quantity, PrimitiveDegreeBounds.termWeight_quantity]
      apply totalDegree_bind_one_le_of_forall
      · exact (mem_restrictTotalDegree _ (d.quantity q) (A.coefficients.quantity q j)).1 (hA.2 q j)
      · intro p
        exact (ih p.1.2 p.2).trans
          (le_termArgumentMaximum (fun i => d.termWeight (args i)) p.1.2)
    | partialOp p => exact False.elim (isEmptyElim p : False)
  | letBind init body hi hb =>
    rw [A.termPolynomial_letBind, PrimitiveDegreeBounds.termWeight_letBind]
    apply totalDegree_bind_one_le_of_forall
    · exact hb j
    · rintro ⟨⟨s, i⟩, k⟩
      cases i with
      | here => exact (hi k).trans (Nat.le_max_right _ _)
      | there i => exact (coordinate_totalDegree_le_one _).trans (Nat.le_max_left _ _)

/-- A source bound above the computed structural weight contains the actual
generic coefficient polynomial. This feeds the exact translation-degree criterion. -/
theorem NaturalStructure.termPolynomial_mem_restrictTotalDegree
    (A : NaturalStructure R sig rank) (d : PrimitiveDegreeBounds sig)
    (hA : A.HasDegreeBounds d) {Γ : List sig.SortType} {s : sig.SortType}
    (t : Term sig Γ s) (j : Fin (rank s)) {n : ℕ} (fits : d.termWeight t ≤ n) :
    A.termPolynomial t j ∈ MvPolynomial.restrictTotalDegree _ R n :=
  (mem_restrictTotalDegree _ n (A.termPolynomial t j)).2
    ((A.termPolynomial_totalDegree_le d hA t j).trans fits)

/-- Capture-free substitution of actual typed terms obeys the same degree
product estimate, through the existing generic polynomial substitution API. -/
theorem NaturalStructure.termPolynomial_substitute_totalDegree_le
    (A : NaturalStructure R sig rank) (d : PrimitiveDegreeBounds sig)
    (hA : A.HasDegreeBounds d) {Γ Δ : List sig.SortType} {s : sig.SortType}
    (t : Term sig Γ s) (θ : Substitution sig Γ Δ) (e : ℕ)
    (hθ : ∀ {a} (i : Var Γ a), d.termWeight (θ i) ≤ e) (j : Fin (rank s)) :
    (A.termPolynomial (t.substitute θ) j).totalDegree ≤ d.termWeight t * e := by
  rw [A.termPolynomial_substitute]
  apply totalDegree_bind_one_le_of_forall
  · exact A.termPolynomial_totalDegree_le d hA t j
  · intro p
    exact (A.termPolynomial_totalDegree_le d hA (θ p.1.2) p.2).trans (hθ p.1.2)

end

end SHIGURE.PolynomialRealizations
