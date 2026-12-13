import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermNaturalMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport
import Formal.SHIGURE.Part1.Substitution
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Polynomial substitution for the actual Part I terms

The constructor formulas use the original `Term.totalValue`, including strict
`letBind`. Total operations and quantities substitute the argument polynomials
into their primitive coefficients through mathlib's `bind₁`. Capture-free term
substitution and arbitrary coefficient homomorphisms preserve these polynomials.

## Implementation notes

All polynomial identities are proved on the generic polynomial algebra, using
the already constructed semantic evaluator. The typed variable positions in a
strict binding determine its head substitution and preserve every old position.
No second term syntax or recursively chosen polynomial interpretation is used.
The empty relation and partial-operation assumptions are those of the actual
polynomial realization structures.
-/

universe u

namespace SHIGURE.Term

/-- Proposition 7.9(4) evaluation helper. With no partial symbols, Part I substitution evaluates
every replacement term to form the new assignment. -/
theorem totalValue_substitute {sig : Signature.{u}} [IsEmpty sig.Partial]
    {Γ Δ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (θ : Substitution sig Γ Δ) (A : Structure sig) (e : Assignment A.carrier Δ) :
    (t.substitute θ).totalValue A e =
      t.totalValue A ⟨fun i => (θ i).totalValue A e⟩ := by
  have h := (t.evaluates_substitute_of_evaluatesAt A θ e
    ⟨fun i => (θ i).totalValue A e⟩ _
    (fun i => Term.evaluates_totalValue A (θ i) e)).1
      (Term.evaluates_totalValue A (t.substitute θ) e)
  exact t.evaluates_unique A _ h (Term.evaluates_totalValue A t _)

end SHIGURE.Term

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}
  {Γ Δ : List sig.SortType} {s : sig.SortType}

/-- Coordinate substitution for a typed tuple of actual terms; `bind₁` consumes this map. -/
def NaturalStructure.termArgumentsPolynomial (A : NaturalStructure R sig rank)
    (args : ∀ {t}, Var Δ t → Term sig Γ t) :
    InputCoordinate rank Δ → MvPolynomial (InputCoordinate rank Γ) R :=
  fun p => A.termPolynomial (args p.1.2) p.2

/-- Proposition 7.9(4) operation rule. Substitute the typed argument coordinates into one output
polynomial of a total symbol at the universal input. -/
theorem NaturalStructure.termPolynomial_total (A : NaturalStructure R sig rank)
    (f : sig.Total) (args : ∀ {t}, Var (sig.totalArity f).inputs t → Term sig Γ t)
    (j : Fin (rank (sig.totalArity f).output)) :
    A.termPolynomial (.app (.total f) args) j =
      bind₁ (A.termArgumentsPolynomial args) (A.coefficients.total f j) := by
  change (A.toStructure (MvPolynomial (InputCoordinate rank Γ) R)).total f
    ⟨fun i => (args i).totalValue _
      ((assignmentCoordinatesEquiv rank _ Γ).symm X)⟩ j = _
  rw [A.toStructure_total_aeval]
  rw [← aeval_eq_bind₁]
  rfl

/-- Proposition 7.9(4) quantity rule. Use the quantity's own input profile and output rank to expand
its application by polynomial substitution. -/
theorem NaturalStructure.termPolynomial_quantity (A : NaturalStructure R sig rank)
    (q : sig.Quantity) (args : ∀ {t}, Var (sig.quantityArity q).inputs t → Term sig Γ t)
    (j : Fin (rank (sig.quantityArity q).output)) :
    A.termPolynomial (.app (.quantity q) args) j =
      bind₁ (A.termArgumentsPolynomial args) (A.coefficients.quantity q j) := by
  change (A.toStructure (MvPolynomial (InputCoordinate rank Γ) R)).quantity q
    ⟨fun i => (args i).totalValue _
      ((assignmentCoordinatesEquiv rank _ Γ).symm X)⟩ j = _
  rw [A.toStructure_quantity_aeval]
  rw [← aeval_eq_bind₁]
  rfl

/-- Strict-binding coordinate substitution: its typed head is replaced and its tail retained. -/
def NaturalStructure.typedSubstitution (A : NaturalStructure R sig rank)
    (init : Term sig Γ s) :
    InputCoordinate rank (s :: Γ) → MvPolynomial (InputCoordinate rank Γ) R
  | ⟨⟨_, .here⟩, j⟩ => A.termPolynomial init j
  | ⟨⟨t, .there i⟩, j⟩ => X ⟨⟨t, i⟩, j⟩

/-- The head coordinate of strict binding reads the initializer polynomial. -/
@[simp] theorem NaturalStructure.typedSubstitution_here (A : NaturalStructure R sig rank)
    (init : Term sig Γ s) (j : Fin (rank s)) :
    A.typedSubstitution init ⟨⟨s, .here⟩, j⟩ = A.termPolynomial init j := rfl

/-- An old coordinate retains its original typed position after eliminating the binder. -/
@[simp] theorem NaturalStructure.typedSubstitution_there (A : NaturalStructure R sig rank)
    (init : Term sig Γ s) {t : sig.SortType} (i : Var Γ t) (j : Fin (rank t)) :
    A.typedSubstitution init ⟨⟨t, .there i⟩, j⟩ = X ⟨⟨t, i⟩, j⟩ := rfl

/-- Proposition 7.9(4) binding rule. Substitute initializer coordinates into the new head position
of the body while fixing all original input coordinates. -/
theorem NaturalStructure.termPolynomial_letBind (A : NaturalStructure R sig rank)
    {t : sig.SortType} (init : Term sig Γ s) (body : Term sig (s :: Γ) t)
    (j : Fin (rank t)) :
    A.termPolynomial (.letBind init body) j =
      bind₁ (A.typedSubstitution init) (A.termPolynomial body j) := by
  rw [← aeval_eq_bind₁]
  let P := MvPolynomial (InputCoordinate rank Γ) R
  let xs : Assignment (fun s => Fin (rank s) → P) Γ :=
    (assignmentCoordinatesEquiv rank P Γ).symm X
  have h := A.termPolynomial_aeval body P
    (Assignment.cons (init.totalValue (A.toStructure P) xs) xs) j
  change body.totalValue (A.toStructure P)
    (Assignment.cons (init.totalValue (A.toStructure P) xs) xs) j = _
  rw [← h]
  apply congrArg (fun f : InputCoordinate rank (s :: Γ) → P =>
    aeval f (A.termPolynomial body j))
  funext ⟨⟨a, i⟩, k⟩
  cases i <;> rfl

/-- Capture-free Part I substitution is mathlib polynomial substitution, including under binders. -/
theorem NaturalStructure.termPolynomial_substitute (A : NaturalStructure R sig rank)
    (t : Term sig Γ s) (θ : Substitution sig Γ Δ) (j : Fin (rank s)) :
    A.termPolynomial (t.substitute θ) j =
      bind₁ (A.termArgumentsPolynomial (fun i => θ i)) (A.termPolynomial t j) := by
  rw [← aeval_eq_bind₁]
  let P := MvPolynomial (InputCoordinate rank Δ) R
  let xs : Assignment (fun s => Fin (rank s) → P) Δ :=
    (assignmentCoordinatesEquiv rank P Δ).symm X
  change (t.substitute θ).totalValue (A.toStructure P) xs j = _
  rw [Term.totalValue_substitute]
  exact (A.termPolynomial_aeval t P
    ⟨fun i => (θ i).totalValue (A.toStructure P) xs⟩ j).symm

/-- Semantic coefficient restriction commutes with the original evaluator's natural family. -/
theorem NaturalStructure.termMap_baseChange {R' : Type u} [CommRing R']
    (A : NaturalStructure R sig rank) (f : R →+* R') (t : Term sig Γ s) :
    (A.baseChange f).termMap t = restrictNaturalMap f (A.termMap t) := by
  apply NaturalMap.ext
  intro S inst alg
  rfl

/-- Arbitrary coefficient transport maps the actual term's polynomial coefficient by coefficient. -/
theorem NaturalStructure.termPolynomial_baseChange {R' : Type u} [CommRing R']
    (A : NaturalStructure R sig rank) (f : R →+* R') (t : Term sig Γ s)
    (j : Fin (rank s)) :
    (A.baseChange f).termPolynomial t j = MvPolynomial.map f (A.termPolynomial t j) := by
  change extract ((A.baseChange f).termMap t) ⟨j⟩ = _
  rw [A.termMap_baseChange f t]
  exact congrFun (extract_restrictNaturalMap f (A.termMap t)) ⟨j⟩

end SHIGURE.PolynomialRealizations
