import Formal.SHIGURE.Part3.QuotientsSymmetry.FinalBehavior
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Two-state witnesses for reachable models and their initial behaviors

In Proposition 9.26 an initial name selects a state, and the prescribed
behavior assigns observations to paths. The Boolean examples vary the set of
names and the prescribed observations independently. The actions from
Construction 9.25 leave each state fixed, so the empty path already distinguishes
the two states. The guarded example uses the strict arrow of `Fin 2` to
separate states with equal observations by the domains of their partial actions.
-/

open CategoryTheory

namespace SHIGURE.FinalBehavior.Examples

/-- A one-sort total model of Construction 9.25, observing the Boolean state itself. -/
def boolTotal : TotalModel (fun _ : Discrete PUnit.{1} => Bool) where
  State _ := Bool
  act _ x := x
  act_id _ _ := rfl
  act_comp _ _ _ := rfl
  observe _ x := x

/-- Proposition 9.26: naming both Boolean states generates the whole total model. -/
theorem boolTotal_reachable : TotalReachable (fun _ => Bool) boolTotal (fun _ a => a) := by
  intro s x
  exact ⟨s, x, 𝟙 s, rfl⟩

/-- Proposition 9.26: no path from the sole initial state `false` can reach `true`. -/
theorem boolTotal_not_reachable : ¬ TotalReachable (fun _ => Unit) boolTotal (fun _ _ => false) := by
  intro h
  obtain ⟨_, _, _, e⟩ := h (Discrete.mk PUnit.unit) true
  exact Bool.false_ne_true e

/-- Proposition 9.26: every path from an initial state reports its named Boolean value. -/
theorem boolTotal_realizes :
    TotalRealizes (fun _ => Bool) boolTotal (fun _ a => a) (fun _ a _ _ => a) := by
  intro _ _
  rfl

/-- Proposition 9.26: the initial state `false` disagrees with the constant `true`
behavior at the empty path. -/
theorem boolTotal_not_realizes :
    ¬ TotalRealizes (fun _ => Unit) boolTotal (fun _ _ => false) (fun _ _ _ _ => true) := by
  intro h
  let s := Discrete.mk PUnit.unit
  exact Bool.false_ne_true (congrFun (congrFun (h s ()) s) (𝟙 s))

/-- A one-sort partial model of Construction 9.25 with two observed states and enabled identity. -/
def boolPartial : PartialModel (fun _ : Discrete PUnit.{1} => Bool) where
  State _ := Bool
  act _ := PFun.id Bool
  act_id _ := rfl
  act_comp _ _ := (PFun.id_comp (PFun.id Bool)).symm
  observe _ x := x

/-- The prescribed partial behavior in Construction 9.25 enables every path and
reports the supplied Boolean on each enabled path. -/
def constantPartial (s : Discrete PUnit.{1}) (b : Bool) :
    PartialOmega (fun _ => Bool) s where
  domain _ := True
  id_mem := trivial
  prefix_closed _ _ _ := trivial
  value _ _ := b

/-- Proposition 9.26: naming both states generates the whole partial model by enabled paths. -/
theorem boolPartial_reachable : PartialReachable (fun _ => Bool) boolPartial (fun _ a => a) := by
  intro s x
  exact ⟨s, x, 𝟙 s, Part.mem_some x⟩

/-- Proposition 9.26: membership in an actual partial path result rules out reaching
`true` from the name for `false`. -/
theorem boolPartial_not_reachable : ¬ PartialReachable (fun _ => Unit) boolPartial (fun _ _ => false) := by
  intro h
  obtain ⟨_, _, _, hx⟩ := h (Discrete.mk PUnit.unit) true
  have e : true = false := Part.mem_some_iff.mp hx
  exact Bool.false_ne_true e.symm

/-- Proposition 9.26: the prescribed partial behavior gives exactly the domains and
observations of both named states. -/
theorem boolPartial_realizes :
    PartialRealizes (fun _ => Bool) boolPartial (fun _ a => a) constantPartial := by
  intro s a
  apply PartialOmega.ext
  · intro t f
    rfl
  · intro t f _ _
    rfl

/-- Proposition 9.26: the always-enabled behavior reporting `true` cannot realize
the name for `false`, as its value at the identity would be wrong. -/
theorem boolPartial_not_realizes :
    ¬ PartialRealizes (fun _ => Unit) boolPartial (fun _ _ => false)
      (fun s _ => constantPartial s true) := by
  intro h
  let s := Discrete.mk PUnit.unit
  exact Bool.false_ne_true
    (congrArg (fun b : PartialOmega (fun _ => Bool) s => b.value (𝟙 s) b.id_mem) (h s ()))

/-- A closed witness for Construction 9.25 and Proposition 9.26: the strict
arrow is defined at only one Boolean state. All observations on shared
defined paths agree, and substituting the other state's behavior fails
the realization test solely at the domain. -/
theorem guardedPartial_realizes_and_separates_domains :
    ∃ (A : PartialModel (fun _ : Fin 2 => Bool))
      (i : ∀ s, Bool → A.State s) (h : ∀ s, Bool → PartialOmega (fun _ : Fin 2 => Bool) s),
      let step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
      PartialRealizes (fun _ => Bool) A i h ∧
      ¬ PartialRealizes (fun _ => Unit) A (fun s _ => i s true) (fun s _ => h s false) ∧
      (∀ (t : Fin 2) (w : (0 : Fin 2) ⟶ t)
        (hf : (A.act w (i 0 false)).Dom) (ht : (A.act w (i 0 true)).Dom),
          A.observe t ((A.act w (i 0 false)).get hf) =
            A.observe t ((A.act w (i 0 true)).get ht)) ∧
      (A.act step (i 0 false)).Dom ∧ ¬ (A.act step (i 0 true)).Dom ∧
      (partialBehavior A).map 0 (i 0 false) ≠ (partialBehavior A).map 0 (i 0 true) := by
  let enabled (s t : Fin 2) (x : Bool) : Prop := s = t ∨ x = false
  have enabled_comp {s t r : Fin 2} (f : s ⟶ t) (g : t ⟶ r) (x : Bool) :
      enabled s r x ↔ enabled s t x ∧ enabled t r x := by
    by_cases hx : x = false
    · simp [enabled, hx]
    · have endpoints : s = r ↔ s = t ∧ t = r := by
        constructor
        · intro e
          have hts : t ≤ s := e.symm ▸ leOfHom g
          have hst := le_antisymm (leOfHom f) hts
          exact ⟨hst, hst.symm.trans e⟩
        · rintro ⟨e, h⟩
          exact e.trans h
      simpa [enabled, hx] using endpoints
  let A : PartialModel (fun _ : Fin 2 => Bool) :=
    { State := fun _ => Bool
      act := fun {s t} _ x => ⟨enabled s t x, fun _ => x⟩
      act_id := fun s => by
        funext x
        exact Part.ext' ⟨fun _ => trivial, fun _ => Or.inl rfl⟩ (fun _ _ => rfl)
      act_comp := fun {s t r} f g => by
        funext x
        refine Part.ext' ?_ (fun _ _ => rfl)
        change enabled s r x ↔ ∃ _ : enabled s t x, enabled t r x
        exact (enabled_comp f g x).trans ⟨fun ⟨hf, hg⟩ => ⟨hf, hg⟩,
          fun ⟨hf, hg⟩ => ⟨hf, hg⟩⟩
      observe := fun _ _ => false }
  let h (s : Fin 2) (x : Bool) : PartialOmega (fun _ : Fin 2 => Bool) s :=
    { domain := fun {t} _ => enabled s t x
      id_mem := Or.inl rfl
      prefix_closed := fun f g he => ((enabled_comp f g x).mp he).1
      value := fun _ _ => false }
  have realizes : PartialRealizes (fun _ => Bool) A (fun _ x => x) h := by
    intro s x
    apply PartialOmega.ext
    · intro t w
      rfl
    · intro t w _ _
      rfl
  let step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hf : (A.act step false).Dom := Or.inr rfl
  have ht : ¬ (A.act step true).Dom := by
    change ¬ ((0 : Fin 2) = 1 ∨ true = false)
    decide
  have differs : (partialBehavior A).map 0 false ≠ (partialBehavior A).map 0 true := by
    intro e
    exact ht (((partial_behavior_eq_iff A false true).mp e).1 1 step |>.mp hf)
  refine ⟨A, fun _ x => x, h, realizes, ?_, ?_, hf, ht, differs⟩
  · intro wrong
    exact differs ((realizes 0 false).trans (wrong 0 ()).symm)
  · intros
    rfl

end SHIGURE.FinalBehavior.Examples
