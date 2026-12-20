import Formal.SHIGURE.Part6.RepairObservation.Linear.Fiber

/-! # Equation outputs on arbitrary observation fibers

## Implementation notes

Sections 20.3 and 21.3. Take the input type to be the subtype of a
known fiber, so even an empty fiber is allowed. Using membership in
the range of an arbitrary function expresses solvability with no
linearity assumption. Evaluating an option by its two constructors
keeps (21.4) meaningful even with no correction values. Only the target
of the decoder needs an inhabitant for extension to unrealized readings.
Propositions and optional answers both supply one.
-/

namespace SHIGURE.Query

open Decision
variable {U A H Y : Type*} (o : U → A)

/-- Extension API for Theorem 20.4. A decoder with an inhabited
target may equivalently be supplied on the whole observation type. -/
theorem selects_iff_total {Z : Type*} [Nonempty Z] (valid : U → Z → Prop) :
    Selects o valid ↔ ∃ g : A → Z, ∀ x, valid x (g (o x)) := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨z⟩ := ‹Nonempty Z›
    refine ⟨Function.extend Subtype.val g (fun _ => z), fun x => ?_⟩
    have he := Subtype.val_injective.extend_apply g (fun _ => z) (Set.rangeFactorization o x)
    exact he.symm ▸ h x
  · rintro ⟨g, h⟩
    exact ⟨fun y => g y.val, h⟩

variable (D : H → Y) (b : U → Y)

/-- The decision part of Section 21.3 for an arbitrary equation.
The total test need only agree with solvability on actual readings. -/
theorem equation_decision_iff :
    (∃ p : A → Prop, ∀ x, p (o x) ↔ b x ∈ Set.range D) ↔
      ∀ x y, o x = o y → (b x ∈ Set.range D ↔ b y ∈ Set.range D) := by
  have e := (selects_eq_iff o (fun x => b x ∈ Set.range D)).symm.trans
    (selects_iff_total o _)
  constructor
  · rintro ⟨p, hp⟩ x y h
    exact (hp x).symm.trans ((congrArg p h).to_iff.trans (hp y))
  · intro h
    obtain ⟨p, hp⟩ := e.mp (fun x y he => propext (h x y he))
    exact ⟨p, fun x => (hp x).symm.to_iff⟩

/-- Numerical part of (21.4) for arbitrary functions. Each realized
observation is either impossible throughout, or has a common soluble
right hand side. No decidability or nonemptiness of H is required. -/
theorem equation_numerical_iff :
    (∃ g : A → Option H, ∀ x,
      (g (o x)).elim (b x ∉ Set.range D) (fun h => D h = b x)) ↔
      ∀ x y, o x = o y → (b x ∈ Set.range D ↔ b y ∈ Set.range D) ∧
        (b x ∈ Set.range D → b x = b y) := by
  rw [← selects_iff_total o (fun x (z : Option H) =>
    z.elim (b x ∉ Set.range D) (fun h => D h = b x)), selects_iff_common]
  constructor
  · intro h x y e
    obtain ⟨z, hz⟩ := h x
    cases z with
    | none =>
      have hx : b x ∉ Set.range D := hz x rfl
      exact ⟨iff_of_false hx (hz y e), fun sol => (hx sol).elim⟩
    | some u =>
      have hx : D u = b x := hz x rfl
      have hy : D u = b y := hz y e
      exact ⟨iff_of_true ⟨u, hx⟩ ⟨u, hy⟩, fun _ => hx.symm.trans hy⟩
  · intro h x
    by_cases hx : b x ∈ Set.range D
    · obtain ⟨u, hu⟩ := hx
      exact ⟨some u, fun y e => hu.trans ((h x y e).2 ⟨u, hu⟩)⟩
    · exact ⟨none, fun y e => mt (h x y e).1.mpr hx⟩

end SHIGURE.Query

namespace SHIGURE.Correction

open Query
variable {R V H Y A : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)
  (F : Set V) (o : V → A)

/-- A total propositional answer on all readings agrees with the
Boolean decision specification on the observed part of a known fiber. -/
theorem decision_iff_total :
    Selects (fun x : F => o x.val) (fun x => E.Decision x.val) ↔
      ∃ p : A → Prop, ∀ v ∈ F, p (o v) ↔ E.Solvable v := by
  rw [E.decision_iff]
  have g := equation_decision_iff (fun x : F => o x.val) E.D (fun x => E.rhs x.val)
  constructor
  · intro h
    obtain ⟨p, hp⟩ := g.mpr fun _ _ e => (h e).to_iff
    exact ⟨p, fun v hv => hp ⟨v, hv⟩⟩
  · rintro ⟨p, hp⟩ x y e
    exact propext (g.mp ⟨p, fun z => hp _ z.property⟩ x y e)

/-- The same full-domain criterion for actual affine corrections,
with both the decision equivalence and the required equality in (21.4). -/
theorem total_numerical_iff :
    (∃ g : A → Option H, ∀ v ∈ F, E.Valid v (g (o v))) ↔
      ∀ v ∈ F, ∀ w ∈ F, o v = o w → (E.Solvable v ↔ E.Solvable w) ∧
        (E.Solvable v → E.rhs v = E.rhs w) := by
  have eqn (v : V) (z : Option H) :
      E.Valid v z ↔ z.elim (E.rhs v ∉ Set.range E.D) (fun h => E.D h = E.rhs v) := by
    cases z <;> exact Iff.rfl
  have g := equation_numerical_iff (fun x : F => o x.val) E.D (fun x => E.rhs x.val)
  constructor
  · rintro ⟨f, hf⟩ v hv w hw e
    exact g.mp ⟨f, fun x => (eqn _ _).mp (hf _ x.property)⟩ ⟨v, hv⟩ ⟨w, hw⟩ e
  · intro h
    obtain ⟨f, hf⟩ := g.mpr fun v w => h _ v.property _ w.property
    exact ⟨f, fun v hv => (eqn _ _).mpr (hf ⟨v, hv⟩)⟩

end SHIGURE.Correction
