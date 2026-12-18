import Formal.SHIGURE.Part6.PartialPresentations.CoveredRanges

/-! # Restricting each occurrence of an existential (Theorem 18.16)

## Implementation notes

Bounds are data indexed by the original Part 1 formula. Each occurrence
of a bound variable gets its own set, even when sorts or subexpressions
repeat. The connective cases merely distribute this data. Forgetting
all restrictions recovers Part 1 semantics on the same assignment.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}} {Γ : List σ.SortType}

/-- A set at each existential node of the given formula. -/
def Bounds (A : Structure σ) : {Γ : List σ.SortType} → Formula σ Γ → Type u
  | _, .atom _ | _, .truth | _, .falsehood => PUnit
  | _, .conj p q | _, .disj p q => Bounds A p × Bounds A q
  | _, .ex (s := s) p => Set (A.carrier s) × Bounds A p

/-- Restricted interpretation of a positive formula. -/
def bounded (A : Structure σ) : {Γ : List σ.SortType} → (p : Formula σ Γ) →
    Bounds A p → Assignment A.carrier Γ → Prop
  | _, .atom a, _, γ => a.Holds A γ
  | _, .truth, _, _ => True
  | _, .falsehood, _, _ => False
  | _, .conj p q, b, γ => bounded A p b.1 γ ∧ bounded A q b.2 γ
  | _, .disj p q, b, γ => bounded A p b.1 γ ∨ bounded A q b.2 γ
  | _, .ex p, b, γ => ∃ x ∈ b.1, bounded A p b.2 (.cons x γ)

/-- The unrestricted choice at every binder, for comparison with Part 1. -/
def allBounds (A : Structure σ) : {Γ : List σ.SortType} → (p : Formula σ Γ) → Bounds A p
  | _, .atom _ | _, .truth | _, .falsehood => PUnit.unit
  | _, .conj p q | _, .disj p q => (allBounds A p, allBounds A q)
  | _, .ex p => (Set.univ, allBounds A p)

/-- Without restrictions the interpreted formula is the original one. -/
theorem bounded_all (A : Structure σ) (p : Formula σ Γ) (γ : Assignment A.carrier Γ) :
    bounded A p (allBounds A p) γ ↔ p.Holds A γ := by
  induction p with
  | atom | truth | falsehood => rfl
  | conj p q hp hq => exact and_congr (hp γ) (hq γ)
  | disj p q hp hq => exact or_congr (hp γ) (hq γ)
  | ex p hp =>
    rw [Formula.holds_ex]
    exact exists_congr fun x => (and_iff_right (Set.mem_univ x)).trans (hp _)

/-- Instantiate the existential rule without exposing the recursion. -/
theorem bounded_ex (A : Structure σ) {s} (p : Formula σ (s :: Γ))
    (U : Set (A.carrier s)) (b : Bounds A p) (γ : Assignment A.carrier Γ) :
    bounded A (.ex p) (U, b) γ ↔ ∃ x ∈ U, bounded A p b (.cons x γ) := Iff.rfl

namespace FullEmbedding

variable {fixed : Set σ.SortType} {A B : Structure σ} (e : FullEmbedding fixed A B)

/-- The range condition at every binder of the formula in Theorem 18.16. -/
def Covers : {Γ : List σ.SortType} → (p : Formula σ Γ) → Bounds A p → Bounds B p → Prop
  | _, .atom _, _, _ | _, .truth, _, _ | _, .falsehood, _, _ => True
  | _, .conj p q, a, b | _, .disj p q, a, b =>
      Covers p a.1 b.1 ∧ Covers q a.2 b.2
  | _, .ex p, a, b => e.Covered a.1 b.1 ∧ Covers p a.2 b.2

/-- At a binder check the fiber construction and then the nested bounds. -/
theorem covers_ex {s} (p : Formula σ (s :: Γ)) (U : Set (A.carrier s)) (V : Set (B.carrier s))
    (a : Bounds A p) (b : Bounds B p) :
    e.Covers (.ex p) (U, a) (V, b) ↔ e.Covered U V ∧ e.Covers p a b := Iff.rfl

/-- Theorem 18.16, formula case. The reverse direction at an existential
uses coverage to obtain a witness in the smaller structure. -/
theorem bounded_iff (p : Formula σ Γ) (a : Bounds A p) (b : Bounds B p) (h : e.Covers p a b)
    (γ : Assignment A.carrier Γ) :
    bounded A p a γ ↔ bounded B p b (γ.map e.hom.onSort) := by
  induction p with
  | atom t => exact e.atom_iff t γ
  | truth | falsehood => rfl
  | conj p q hp hq => exact and_congr (hp _ _ h.1 γ) (hq _ _ h.2 γ)
  | disj p q hp hq => exact or_congr (hp _ _ h.1 γ) (hq _ _ h.2 γ)
  | ex p hp =>
    obtain ⟨hu, hc⟩ := h
    constructor
    · rintro ⟨x, hx, ht⟩
      exact ⟨_, (hu.mem_iff x).mp hx, by
        simpa only [Assignment.map_cons] using (hp _ _ hc (.cons x γ)).mp ht⟩
    · rintro ⟨y, hy, ht⟩
      obtain ⟨x, hx, rfl⟩ := hu.lift hy
      refine ⟨x, hx, (hp _ _ hc (.cons x γ)).mpr ?_⟩
      simpa only [Assignment.map_cons] using ht

end FullEmbedding
end SHIGURE.Observation
