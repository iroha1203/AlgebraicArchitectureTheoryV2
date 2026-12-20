import Formal.SHIGURE.Part6.LocalVisibilityGluing.Gluing
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Fin.Basic

/-! # Why overlap injectivity and support matter

Examples for the two supplementary statements after Theorem 20.22.

## Implementation notes

In the first cover a third patch fixes a shared bit. The first pair can
publish a constant because the other two comparisons still force agreement.
In the second cover a missing condition compares two separate patches.
These examples use the original coordinate restrictions, including the
empty overlap, to exhibit the effect of each hypothesis.
-/

namespace SHIGURE.LocalVisibility.Examples

namespace ThirdPatch

/-- Three copies of one coordinate. -/
def patches (_ : Fin 3) : Set Unit := Set.univ

/-- The third patch fixes the bit to true. The first two patches are free. -/
def rules : Rules (fun _ : Unit => Bool) (fun _ : Fin 3 => Unit) where
  support _ _ := Set.univ
  test i _ x := i = 2 → x ⟨(), trivial⟩ = true

/-- Each test is local on the chosen cover. -/
theorem inside : ∀ i a, rules.support i a ⊆ patches i :=
  fun _ _ => Set.subset_univ _

/-- No further Law restricts these locally admissible points. -/
def F (i : Fin 3) : Set (rules.candidates patches inside i) := Set.univ

/-- The actual restrictions on this three-patch cover. -/
abbrev S := rules.shared patches inside

/-- The first pair in the three-patch comparison. -/
def firstPair : Pair (Fin 3) := ⟨(0, 1), by decide⟩

/-- The two comparisons with the third patch transmit the bit, while
the first comparison drops it. -/
def compressed (d : Pair (Fin 3)) (w : Overlap (fun _ => Bool) patches d) : Bool :=
  if d.val = (0, 1) then false else w ⟨(), trivial, trivial⟩

/-- Both endpoints supply the specified comparison from the published bit. -/
theorem available :
    S.Available (fun _ x => x.val ⟨(), trivial⟩) compressed :=
  fun d => ⟨(fun b => if d.val = (0, 1) then false else b),
    (fun b => if d.val = (0, 1) then false else b), rfl, rfl⟩

/-- Two families with opposite bits on the first pair and the prescribed
bit on the third patch. -/
def family (b : Bool) (i : Fin 3) : F i :=
  ⟨⟨fun _ => if i = 2 then true else b, fun _ h => if_pos h⟩, trivial⟩

/-- A constant local disclosure cannot supply the other two comparisons. -/
theorem unavailable_constant :
    ¬ S.Available (fun _ _ => false) compressed := by
  intro h
  let d : Pair (Fin 3) := ⟨(0, 2), by decide⟩
  obtain ⟨l, _, hl, _⟩ := h d
  have e : false = true :=
    (congrFun hl (family false 0).val).trans (congrFun hl (family true 0).val).symm
  contradiction

/-- Injectivity fails on values attained by the local solutions. -/
theorem not_injective_on_seen :
    ¬ Set.InjOn (compressed firstPair) (S.seen F firstPair) := by
  intro h
  have he := h (x₁ := S.first firstPair (family false 0).val)
    (x₂ := S.first firstPair (family true 0).val)
    (Or.inl ⟨family false, rfl⟩) (Or.inl ⟨family true, rfl⟩) rfl
  have : false = true := congrFun he ⟨(), trivial, trivial⟩
  contradiction

/-- The supplementary claim after Theorem 20.22. Public matching is
faithful despite noninjectivity on attained values of the first pair. -/
theorem faithful : S.Faithful F compressed := by
  apply (S.faithful_iff F compressed).mpr
  intro x hx d
  funext v
  obtain ⟨⟨⟩, h⟩ := v
  by_cases hd : d.val = (0, 1)
  · have h₀ := hx ⟨(0, 2), by decide⟩
    have h₁ := hx ⟨(1, 2), by decide⟩
    obtain ⟨d, hp⟩ := d
    change d = (0, 1) at hd
    subst d
    exact h₀.trans h₁.symm
  · have he := hx d
    rw [compressed, compressed, if_neg hd, if_neg hd] at he
    exact he

/-- Unique reconstruction on this cover survives compression of the first pair. -/
theorem unique_gluing :
    ∀ x ∈ S.published F compressed, ∃! y, rules.restrictions patches inside F y = x :=
  (rules.faithful_iff_unique_gluing patches inside F (fun _ => ⟨0, trivial⟩) _).mp faithful

end ThirdPatch

namespace OmittedCondition

/-- Each of two patches sees only its own coordinate. -/
def patches (i : Bool) : Set Bool := {i}

/-- The required condition equates both coordinates. -/
def required : Rules (fun _ : Bool => Bool) (fun _ : Unit => Unit) where
  support _ _ := Set.univ
  test _ _ x := x ⟨false, trivial⟩ = x ⟨true, trivial⟩

/-- The required support cannot be assigned to either patch. -/
theorem no_host : ¬ ∃ i, required.support () () ⊆ patches i := by
  rintro ⟨i, hi⟩
  have h₀ : false = i := hi (show false ∈ required.support () () from trivial)
  have h₁ : true = i := hi (show true ∈ required.support () () from trivial)
  exact Bool.false_ne_true (h₀.trans h₁.symm)

/-- After omitting the condition both patches have no tests left. -/
def remaining : Rules (fun _ : Bool => Bool) (fun _ : Bool => Empty) where
  support _ a := a.elim
  test _ a := a.elim

/-- Locality of the remaining tests on the split cover. -/
theorem inside : ∀ i a, remaining.support i a ⊆ patches i :=
  fun _ a => a.elim

/-- All candidates pass the remaining local checks. -/
def F (i : Bool) : Set (remaining.candidates patches inside i) := Set.univ

/-- The unequal assignment on the two disjoint patches. -/
def unequal : remaining.solutions patches inside F :=
  ⟨⟨id, fun _ a => a.elim⟩, fun _ => trivial⟩

/-- The original independent condition admits a constant object. -/
theorem constant_allowed : (fun _ => false) ∈ required.omega :=
  fun _ _ => rfl

/-- Even an actual match can fail to come from any allowed object when
a condition crossing two patches is dropped. -/
theorem matching_without_realization :
    remaining.restrictions patches inside F unequal ∈
      (remaining.shared patches inside).actual F ∧
    ¬ ∃ x : required.omega, ∀ i,
        (patches i).restrict x.val =
          (remaining.restrictions patches inside F unequal i).val.val := by
  refine ⟨remaining.restrictions_actual patches inside F unequal, ?_⟩
  rintro ⟨x, hx⟩
  have h₀ : x.val false = false := congrFun (hx false) ⟨false, rfl⟩
  have h₁ : x.val true = true := congrFun (hx true) ⟨true, rfl⟩
  exact Bool.false_ne_true (h₀.symm.trans ((x.property () ()).trans h₁))

end OmittedCondition
end SHIGURE.LocalVisibility.Examples
