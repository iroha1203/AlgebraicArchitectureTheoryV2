import Formal.SHIGURE.Part6.OccurrenceIdentity.PrimitiveOccurrences

/-! # Finite input to Proposition 17.3

## Implementation notes

Lists expose the input enumeration order for reproducible derivations. We need
only the names of tables carrying records, so the ambient relation signature can
be infinite. The equality tests are on sorts and occurrences. Operation and
relation names are not compared, since each table is processed separately.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {E : σ.SortType → Type u}

/-- A node of the derivation is a pair in a single sort. -/
abbrev Pair {σ : Signature.{u}} (E : σ.SortType → Type u) := Σ s, E s × E s

/-- Finite enumerations of the input of Proposition 17.3.
The list of active tables need only cover positive rows since a conflict needs both signs. -/
structure Enumeration (P : System (σ := σ) E) where
  sorts : List σ.SortType
  values : ∀ s, List (E s)
  operations : List (Operation σ)
  fixed : List σ.SortType
  requests : List (Pair (σ := σ) E)
  active : List (Table σ)
  rows : Bool → (t : Table σ) → List (Assignment E t.context)
  mem_sorts : ∀ s, s ∈ sorts
  mem_values : ∀ s x, x ∈ values s
  mem_operations : ∀ e, e ∈ operations
  mem_fixed : ∀ s, s ∈ fixed ↔ s ∈ P.fixed
  mem_requests : ∀ s x y, ⟨s, x, y⟩ ∈ requests ↔ P.request s x y
  mem_active : ∀ t x, x ∈ P.rows true t → t ∈ active
  mem_rows : ∀ b t x, x ∈ rows b t ↔ x ∈ P.rows b t

/-- Pairs of corresponding entries, in argument order. -/
def coordinates : {Γ : List σ.SortType} → Assignment E Γ → Assignment E Γ →
    List (Pair (σ := σ) E)
  | [], _, _ => []
  | s :: _, x, y => ⟨s, x.head, y.head⟩ :: coordinates x.tail y.tail

/-- Evaluating a predicate on the premise list tests all typed positions. -/
theorem coordinates_iff (R : Pair (σ := σ) E → Prop) {Γ : List σ.SortType}
    (x y : Assignment E Γ) :
    (∀ a ∈ coordinates x y, R a) ↔ ∀ ⦃s⦄ (i : Var Γ s), R ⟨s, x i, y i⟩ := by
  induction Γ with
  | nil =>
    constructor
    · intro _ _ i; nomatch i
    · simp [coordinates]
  | cons s Γ ih =>
    rw [coordinates, List.forall_mem_cons, ih]
    constructor
    · rintro ⟨h, t⟩ _ i
      cases i with
      | here => exact h
      | there j => exact t j
    · exact fun h => ⟨h .here, fun _ i => h (.there i)⟩

/-- The list test used both to fire output rules and to detect signed conflicts. -/
theorem coordinates_related (θ : ∀ s, Setoid (E s)) {Γ : List σ.SortType}
    (x y : Assignment E Γ) :
    (∀ a ∈ coordinates x y, (θ a.1).r a.2.1 a.2.2) ↔ Related θ x y :=
  coordinates_iff (fun a => (θ a.1).r a.2.1 a.2.2) x y

end SHIGURE.Occurrence
