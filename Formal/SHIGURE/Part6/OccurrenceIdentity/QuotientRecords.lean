import Formal.SHIGURE.Part6.OccurrenceIdentity.PrimitiveOccurrences

/-! # Quotient records and conflicts (Theorem 17.2)

The graph of each symbol on quotient carriers is the image of its recorded rows.
Its inputs are the tail of a Chapter 1 assignment and its output is the head.
All table images below use the same coordinatewise projection.
-/

namespace SHIGURE.Occurrence.System

universe u

variable {σ : Signature.{u}} {E : σ.SortType → Type u}
  (P : System (σ := σ) E) (θ : ∀ s, Setoid (E s))

/-- Image membership on representatives, for testing saturation of a signed table. -/
theorem project_mem_imageRows_iff (b : Bool) (t : Table σ) (x : Assignment E t.context) :
    project θ x ∈ P.imageRows θ b t ↔ ∃ y ∈ P.rows b t, Related θ y x := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, (project_eq_iff θ y x).mp h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, (project_eq_iff θ y x).mpr h⟩

/-- The partial domain convention of Definition 17.1 survives projection. -/
theorem imageRows_output_domain (p : σ.Partial) (x)
    (hx : x ∈ P.imageRows θ true (.graph (.partialOp p))) :
    x.tail ∈ P.imageRows θ true (.domain p) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y.tail, P.output_domain p y hy, rfl⟩

/-- Equation (17.1) is exactly single-valuedness on the positive quotient graphs. -/
theorem functional_iff_imageRows_singleValued :
    P.Functional θ ↔ ∀ (e : Operation σ) (x y),
      x ∈ P.imageRows θ true (.graph e) → y ∈ P.imageRows θ true (.graph e) →
      x.tail = y.tail → x.head = y.head := by
  constructor
  · rintro h e _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxy
    exact Quotient.sound (h e x y hx hy ((project_eq_iff θ x.tail y.tail).mp hxy))
  · intro h e x y hx hy hxy
    exact Quotient.exact (h e (project θ x) (project θ y) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      ((project_eq_iff θ x.tail y.tail).mpr hxy))

/-- Theorem 17.2 gives unique recorded outputs even if a consistency test fails. -/
theorem closure_imageRows_singleValued (e : Operation σ) (x y)
    (hx : x ∈ P.imageRows P.closure true (.graph e))
    (hy : y ∈ P.imageRows P.closure true (.graph e)) (hxy : x.tail = y.tail) :
    x.head = y.head :=
  (P.functional_iff_imageRows_singleValued P.closure).mp P.closure_functional e x y hx hy hxy

/-- Theorem 17.2, detecting both kinds of quotient conflicts on representatives. -/
theorem separated_iff_compatible : P.Separated θ ↔ P.Compatible θ := by
  constructor
  · rintro ⟨hf, hr⟩
    refine ⟨fun s hs _ _ h => hf s hs (Quotient.sound h), ?_⟩
    intro t x y hx hy hxy
    exact hr t (project θ y) ⟨x, hx, (project_eq_iff θ x y).mpr hxy⟩ ⟨y, hy, rfl⟩
  · rintro ⟨hf, hr⟩
    refine ⟨fun s hs _ _ h => hf s hs _ _ (Quotient.exact h), ?_⟩
    rintro t _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact hr t x y hx hy ((project_eq_iff θ x y).mp h.symm)

/-- Theorem 17.2, the two tests for the least functional family, with literal equality
of relations on the prescribed value carriers. -/
theorem closure_separated_iff :
    P.Separated P.closure ↔
      (∀ s ∈ P.fixed, (P.closure s).r = Eq) ∧
      ∀ t x y, x ∈ P.rows true t → y ∈ P.rows false t → ¬ Related P.closure x y := by
  rw [P.separated_iff_compatible]
  constructor
  · rintro ⟨hf, hr⟩
    refine ⟨fun s hs => ?_, hr⟩
    funext x y
    exact propext ⟨hf s hs x y, fun h => h ▸ (P.closure s).refl x⟩
  · rintro ⟨hf, hr⟩
    refine ⟨fun s hs x y h => ?_, hr⟩
    rwa [hf s hs] at h

/-- Theorem 17.2, any particular pair of coinciding tuples still coincides in
every functional quotient satisfying the requests. -/
theorem project_eq_of_closure (a : P.Extends θ) (b : P.Functional θ)
    {Γ : List σ.SortType} {x y : Assignment E Γ} (h : project P.closure x = project P.closure y) :
    project θ x = project θ y := by
  have hxy := (project_eq_iff P.closure x y).mp h
  exact (project_eq_iff θ x y).mpr fun s i => P.closure_le θ a b s (hxy i)

/-- Theorem 17.2, failure of either test at the least family rules out separation
in every functional quotient satisfying the requests. -/
theorem not_separated_of_not_compatible_closure (a : P.Extends θ) (b : P.Functional θ)
    (h : ¬ P.Compatible P.closure) : ¬ P.Separated θ := by
  intro hθ
  apply h
  refine ⟨fun s hs _ _ hxy => hθ.1 s hs (Quotient.sound (P.closure_le θ a b s hxy)), ?_⟩
  intro t x y hx hy hxy
  have he := P.project_eq_of_closure θ a b ((project_eq_iff P.closure x y).mpr hxy)
  exact hθ.2 t (project θ y) ⟨x, hx, he⟩ ⟨y, hy, rfl⟩

end SHIGURE.Occurrence.System
