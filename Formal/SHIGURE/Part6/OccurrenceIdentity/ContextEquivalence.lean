import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientRecords

/-! # Context equivalence and sound identification (Definition 17.4)

## Implementation notes

A reading is a partial function into its own fixed result type. Chapter 1 already
uses Part for this purpose, retaining the domain without decidability. Its Option
comparison below realizes the extra undefined value of (17.2). Subsets are
indexed by their contexts, allowing any selection of domains and relations.

A prescribed quotient evaluator, when present, must itself agree with the reading.
Its input is the whole family of setoids, since an expression may compare
outputs of a different sort from its argument. Mere constancy on classes
would not test the evaluation of a specified expression.
-/

namespace SHIGURE.Occurrence

universe u v

variable {σ : Signature.{u}} {E : σ.SortType → Type u}

/-- A reading with its own result set, including the case of empty domain. -/
structure Reading {S : Type u} (E : S → Type u) (s : S) where
  /-- Fixed set of possible results. -/
  Result : Type u
  /-- Domain and evaluation before taking a quotient. -/
  read : E s → Part Result
  /-- An optional prescribed evaluation on each quotient, e.g. from syntax. -/
  prescribed : (θ : ∀ i, Setoid (E i)) → Option (Quotient (θ s) → Part Result) := fun _ => none

namespace Reading

variable {S : Type u} {E : S → Type u} {s : S} (c : Reading E s)

/-- The extra summand of (17.2) separates undefined from every genuine value. -/
noncomputable def total (x : E s) : Option c.Result := by
  classical
  exact (c.read x).toOption

/-- Comparison between (17.2) and Chapter 1 partial evaluation. -/
theorem total_eq_iff (x y : E s) : c.total x = c.total y ↔ c.read x = c.read y := by
  classical
  constructor
  · intro h
    apply Part.ext
    intro a
    change (c.read x).toOption = (c.read y).toOption at h
    rw [← Part.mem_toOption, ← Part.mem_toOption, h]
  · intro h
    change (c.read x).toOption = (c.read y).toOption
    rw [h]

/-- Condition 3 of Definition 17.4 includes any prescribed evaluation on syntax. -/
def Descends (θ : ∀ i, Setoid (E i)) : Prop :=
  ∃ f : Quotient (θ s) → Part c.Result,
    (∀ g ∈ c.prescribed θ, g = f) ∧ ∀ x, c.read x = f (Quotient.mk (θ s) x)

/-- Statement of domain pullback and value preservation for an actual evaluator. -/
theorem evaluation_iff (θ : ∀ i, Setoid (E i)) (f : Quotient (θ s) → Part c.Result) :
    (∀ x, c.read x = f (Quotient.mk (θ s) x)) ↔
      (∀ x, (c.read x).Dom ↔ (f (Quotient.mk (θ s) x)).Dom) ∧
      (∀ x h k, (c.read x).get h = (f (Quotient.mk (θ s) x)).get k) := by
  constructor
  · intro h
    refine ⟨fun x => by rw [h x], fun x => ?_⟩
    rw [h x]
    exact fun _ _ => rfl
  · exact fun h x => Part.ext' (h.1 x) (h.2 x)

/-- An arbitrary partial reading descends exactly when it is constant on classes. -/
theorem descends_iff {θ : ∀ i, Setoid (E i)} (h : c.prescribed θ = none) :
    c.Descends θ ↔ ∀ x y, (θ s).r x y → c.read x = c.read y := by
  constructor
  · rintro ⟨f, _, hf⟩ x y hxy
    rw [hf, hf, Quotient.sound hxy]
  · intro k
    exact ⟨Quotient.lift c.read (fun {x y} => k x y), by simp [h], fun _ => rfl⟩

end Reading

/-- Selected subsets of typed products and permitted one-place contexts. -/
structure Vocabulary {σ : Signature.{u}} (E : σ.SortType → Type u) where
  /-- Full subsets to be preserved and reflected, distinct from individual signed rows. -/
  subsets : ∀ Γ, Set (Set (Assignment E Γ))
  /-- Permitted contexts at each sort. -/
  uses : ∀ s, Set (Reading E s)

namespace Vocabulary

variable (V : Vocabulary (σ := σ) E)

/-- Equation (17.2), given by agreement of partial readings. -/
def agreement (s : σ.SortType) : Setoid (E s) where
  r x y := ∀ c ∈ V.uses s, c.read x = c.read y
  iseqv := {
    refl := fun _ _ _ => rfl
    symm := fun h c hc => (h c hc).symm
    trans := fun h k c hc => (h c hc).trans (k c hc) }

/-- Explicit totalized form of the relation (17.2). -/
theorem agreement_iff (s) (x y : E s) :
    (V.agreement s).r x y ↔ ∀ c ∈ V.uses s, c.total x = c.total y :=
  ⟨fun h c hc => (c.total_eq_iff x y).mpr (h c hc),
   fun h c hc => (c.total_eq_iff x y).mp (h c hc)⟩

/-- Definition 17.4, the three independent conditions on a candidate family. -/
def Sound (P : System (σ := σ) E) (θ : ∀ s, Setoid (E s)) : Prop :=
  (P.Extends θ ∧ P.Functional θ ∧ P.Separated θ) ∧
  (∀ Γ Q, Q ∈ V.subsets Γ → ∃ T, Q = project θ ⁻¹' T) ∧
  ∀ s c, c ∈ V.uses s → c.Descends θ

/-- Equation (17.3) for arbitrary partial records and arbitrary contexts. -/
theorem Sound.bounds {V : Vocabulary (σ := σ) E} {P : System (σ := σ) E}
    {θ : ∀ s, Setoid (E s)} (h : V.Sound P θ) (s) (x y : E s) :
    ((P.closure s).r x y → (θ s).r x y) ∧ ((θ s).r x y → (V.agreement s).r x y) := by
  refine ⟨P.closure_le θ h.1.1 h.1.2.1 s, ?_⟩
  intro hxy c hc
  obtain ⟨f, _, hf⟩ := h.2.2 s c hc
  rw [hf, hf, Quotient.sound hxy]

end Vocabulary
end SHIGURE.Occurrence
