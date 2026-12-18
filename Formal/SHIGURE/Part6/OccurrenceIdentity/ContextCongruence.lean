import Formal.SHIGURE.Part6.OccurrenceIdentity.CompleteRecords

/-! # Congruence and the coarsest sound identification (Theorem 17.6)

Induction runs over the input list, independently of the size of the carriers.
For output congruence we replace coordinates in the composite reading. The
intermediate tuples need no chosen outputs, even for partial operations.
The requests enter only when we classify sound identifications.
-/

namespace SHIGURE.Occurrence.Complete

universe u

variable {σ : Signature.{u}} {A : Structure σ} (D : Complete A)

/-- The coordinate replacement step of Theorem 17.6. Each section of the
tuple reading belongs to the grammar of Setting 17.5. -/
theorem agreement_eval {Γ : List σ.SortType} {Z : Type u} (f : Assignment A.carrier Γ → Part Z)
    (hf : ∀ s (k : Hole A.carrier Γ s), Generated D s Z (fun a => f (k.fill a)))
    {x y : Assignment A.carrier Γ} (h : Related D.vocabulary.agreement x y) : f x = f y := by
  induction Γ with
  | nil => rw [x.eq_empty, y.eq_empty]
  | cons s Γ ih =>
    have hh : f (Assignment.cons x.head x.tail) = f (Assignment.cons y.head x.tail) :=
      (D.agreement_iff s x.head y.head).mp (h .here) _ _ (hf s (.first x.tail))
    have ht := ih (fun z => f (Assignment.cons y.head z))
      (fun t k => hf t (.later y.head k)) (x := x.tail) (y := y.tail)
      (fun _ i => h (.there i))
    simpa only [Assignment.cons_head_tail] using hh.trans ht

/-- Theorem 17.6, the full partial domain is invariant by its basic truth readings. -/
theorem agreement_domain_iff (p : σ.Partial)
    {x y : Assignment A.carrier (σ.partialArity p).inputs}
    (h : Related D.vocabulary.agreement x y) :
    x ∈ A.partialDomain p ↔ y ∈ A.partialDomain p :=
  (truth_eq_iff.{u} _ _).mp (D.agreement_eval (fun z => truth.{u} (z ∈ A.partialDomain p))
    (fun _ k => .domain p k) h)

/-- Theorem 17.6, the full relation is invariant by its basic truth readings. -/
theorem agreement_relation_iff (r : σ.Rel)
    {x y : Assignment A.carrier (σ.relInputs r)}
    (h : Related D.vocabulary.agreement x y) :
    x ∈ A.relation r ↔ y ∈ A.relation r :=
  (truth_eq_iff.{u} _ _).mp (D.agreement_eval (fun z => truth.{u} (z ∈ A.relation r))
    (fun _ k => .relation r k) h)

/-- Theorem 17.6, the identity readings distinguish every pair of fixed values. -/
theorem agreement_fixed (s) (hs : s ∈ D.fixed) {x y : A.carrier s}
    (h : (D.vocabulary.agreement s).r x y) : x = y :=
  Part.some_injective ((D.agreement_iff s x y).mp h _ _ (.fixed hs))

/-- Theorem 17.6, operation substitution makes every generated output reading
constant along pairs of positive rows with equivalent inputs. -/
theorem agreement_functional : D.system.Functional D.vocabulary.agreement := by
  intro e x y hx hy h
  apply (D.agreement_iff _ x.head y.head).mpr
  intro Z f hf
  have he := D.agreement_eval (fun z => (A.applyOp e z).bind f)
    (fun _ k => .substOp e k hf) h
  simpa only [Part.eq_some_iff.mpr hx.2, Part.eq_some_iff.mpr hy.2, Part.bind_some] using he

variable {θ : ∀ s, Setoid (A.carrier s)}

/-- Theorem 17.6, pullback of each designated set in any finer quotient.
The quotient set is its ordinary image under the coordinatewise projection. -/
theorem designated_pullback
    (hle : ∀ s x y, (θ s).r x y → (D.vocabulary.agreement s).r x y)
    {Γ} {Q : Set (Assignment A.carrier Γ)} (hQ : Designated A Γ Q) :
    Q = project θ ⁻¹' (project θ '' Q) := by
  apply Set.ext
  intro x
  refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, e⟩
  have h : Related D.vocabulary.agreement y x :=
    fun s i => hle s _ _ ((project_eq_iff θ y x).mp e i)
  cases hQ with
  | domain p => exact (D.agreement_domain_iff p h).mp hy
  | relation r => exact (D.agreement_relation_iff r h).mp hy

/-- Theorem 17.6, every refinement separates the signed records of Setting 17.5.
The negative graph case uses the absence of explicit negative outputs. -/
theorem separated_of_le_agreement
    (hle : ∀ s x y, (θ s).r x y → (D.vocabulary.agreement s).r x y) :
    D.system.Separated θ := by
  apply (D.system.separated_iff_compatible θ).mpr
  refine ⟨fun s hs x y h => D.agreement_fixed s hs (hle s x y h), ?_⟩
  intro t x y hx hy h
  have hxy : Related D.vocabulary.agreement x y := fun s i => hle s _ _ (h i)
  cases t with
  | graph e => exact Bool.noConfusion hy.1
  | domain p => exact Bool.noConfusion (hy.mpr ((D.agreement_domain_iff p hxy).mp (hx.mp rfl)))
  | relation r =>
    exact Bool.noConfusion (hy.mpr ((D.agreement_relation_iff r hxy).mp (hx.mp rfl)))

/-- Theorem 17.6, evaluations descend with their domains independently of requests.
Setting 17.5 gives these readings by partial maps. -/
theorem agreement_descends (s) (c : Reading (A.carrier s)) (hc : c ∈ D.vocabulary.uses s) :
    c.Descends (D.vocabulary.agreement s) :=
  (c.descends_iff (hc.2 _)).mpr fun _ _ h => h c hc

/-- Theorem 17.6, a candidate is sound precisely when it satisfies the requests
and the operation law and refines the generated equivalence. -/
theorem sound_iff (θ : ∀ s, Setoid (A.carrier s)) :
    D.vocabulary.Sound D.system θ ↔
      D.system.Extends θ ∧ D.system.Functional θ ∧
      ∀ s x y, (θ s).r x y → (D.vocabulary.agreement s).r x y := by
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2.1, fun s x y => (h.bounds s x y).2⟩
  · rintro ⟨a, b, hle⟩
    refine ⟨⟨a, b, D.separated_of_le_agreement hle⟩, ?_, ?_⟩
    · exact fun _ _ hQ => ⟨_, D.designated_pullback hle hQ⟩
    · intro s c hc
      exact (c.descends_iff (hc.2 _)).mpr fun x y h => hle s x y h c hc

/-- Theorem 17.6, classification by the two inclusions (17.3) and operation
congruence. The least functional family already contains every request. -/
theorem sound_iff_bounds (θ : ∀ s, Setoid (A.carrier s)) :
    D.vocabulary.Sound D.system θ ↔
      D.system.Functional θ ∧ ∀ s x y,
        ((D.system.closure s).r x y → (θ s).r x y) ∧
        ((θ s).r x y → (D.vocabulary.agreement s).r x y) := by
  constructor
  · exact fun h => ⟨h.1.2.1, h.bounds⟩
  · rintro ⟨b, h⟩
    exact (D.sound_iff θ).mpr
      ⟨fun s x y hr => (h s x y).1 (D.system.closure_extends s x y hr),
       b, fun s x y => (h s x y).2⟩

/-- Theorem 17.6, under (17.4) the generated equivalence is sound and contains
every sound identification, sort by sort. -/
theorem agreement_greatest
    (h : ∀ s x y, (D.system.closure s).r x y → (D.vocabulary.agreement s).r x y) :
    D.vocabulary.Sound D.system D.vocabulary.agreement ∧
      ∀ θ, D.vocabulary.Sound D.system θ →
        ∀ s x y, (θ s).r x y → (D.vocabulary.agreement s).r x y :=
  ⟨(D.sound_iff_bounds _).mpr ⟨D.agreement_functional, fun s x y => ⟨h s x y, id⟩⟩,
   fun _ hθ s x y => (hθ.bounds s x y).2⟩

/-- Theorem 17.6, existence is equivalent to the single test (17.4) for the
least functional family of Theorem 17.2. -/
theorem exists_sound_iff :
    (∃ θ, D.vocabulary.Sound D.system θ) ↔
      ∀ s x y, (D.system.closure s).r x y → (D.vocabulary.agreement s).r x y := by
  constructor
  · rintro ⟨θ, h⟩ s x y hxy
    exact (h.bounds s x y).2 ((h.bounds s x y).1 hxy)
  · exact fun h => ⟨_, (D.agreement_greatest h).1⟩

end SHIGURE.Occurrence.Complete
